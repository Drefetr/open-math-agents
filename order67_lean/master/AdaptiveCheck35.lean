import order67_lean.master.AdaptiveBill35
import order67_lean.master.SlopeCheck35

/-! Price the first comparison with its actual number of active hits.
The second comparison is used only for direct colourings. -/
namespace Erdos151.Order67.Master.Spend35.Adaptive
open Reduction Lower33 LowerPrices PurePrices
open Exterior41 hiding shift
open Sloped (Cell PlainBound checkOne edge cost value)
open scoped Classical
open private many_bound from order67_lean.lowerprices.Pure
open private keep_ADD keep_MUL keep_NEG sum_neg At.index from order67_lean.master.PurePrices
open private covers clip term_total all_rates from order67_lean.master.SlopeUse35
open private shift lift intercept interpolate from order67_lean.master.SlopeCheck35
variable {G : Host} {e ehi w lo g u : Int} {hit miss q β : Nat} {P : Prices}

private theorem base_row (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (hi : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G hit miss) (ub : Selection.width G ≤ u)
    (s : V → Row) (a : ∀ x, At G x (s x)) (x : V)
    (rt : (s x).root = 0 ∨ 6 ≤ (s x).b) (cl : (s x).clip = 0 ∨ 10 ≤ (s x).b ∧ (s x).b ≤ 13)
    (pri : ∀ i ∈ (s x).priv, LowerPrices.allowed (s x).index i = true) :
    0 ≤ value hit (steps miss (s x)) u (s x) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) := by
  have nonroot : 0 ≤ ((s x).root : Int) *
      (u - Sloped.feeAt hit (steps miss (s x)) (s x).d ((s x).b-(s x).t) -
        2*neighbours (Selection.bareNet G) (fun y => (degree G y : Int) + Reduction.bareDegree G y) x) := by
    rcases rt with zero|big
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    have hx : high G x := by change 6 ≤ Reduction.bareDegree G x; rw [← (a x).bare];exact big
    have hxval : (s x).b-(s x).t = Selection.r G x := by
      rw [(a x).bare,(a x).high,Initial34.ht]
      have := Initial34.br part x
      omega
    unfold steps
    rw [(a x).deg,hxval]
    have := root x hx
    unfold feeAt at this
    omega
  have nonclip : 0 ≤ ((s x).clip : Int) *
      (privateContact G x - floor (s x).b (s x).t) := by
    rcases cl with zero|⟨big,_⟩
    · simp [zero]
    apply Int.mul_nonneg (by omega)
    rw [(a x).bare] at big ⊢
    rw [(a x).high]
    have := clip f done part p pr x big
    omega
  rw [At.index (a x) part] at pri
  have nonpriv := many_bound pr x (s x).priv pri
  rw [hi] at nonpriv
  have bs (y : V) := (a y).bare
  have ts (y : V) := (a y).high
  have ds (y : V) := (a y).deg
  have is (y : V) := At.index (a y) part
  have mass : Exterior41.total (fun y => keep (Reduction.Bare G x y) (charge (s x) (s y))) =
      -((highBare G x : Int) * (s x).highRate +
        ((Reduction.bareDegree G x : Int) - highBare G x) * (s x).lowRate) +
      ((s x).root : Int) * (-(2*neighbours (Selection.bareNet G)
        (fun y => (degree G y : Int) + Reduction.bareDegree G y) x)) +
      ((s x).clip : Int) * Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (2 * ((Reduction.bareDegree G y:Int) - highBare G y))) +
      Exterior41.total (fun y => keep (Reduction.Bare G x y)
        (((s x).priv.map fun i => (i.price : Int)*privateB (key G x) (key G y) i).sum)) := by
    simp only [charge,bs,ts,ds,is,keep_ADD,keep_MUL,keep_NEG,total_add,total_mul,sum_neg,
      bare_total,neighbours,Selection.bareNet]
  rw [mass]
  unfold privateContact at nonclip
  rw [hi] at nonclip
  unfold Sloped.value
  simp only [bs,ts,ds,is,Int.mul_sub,Int.mul_add,Int.mul_neg] at nonroot nonclip ⊢
  omega

private theorem priced (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G hit miss) (slope : PlainBound G hit)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
    (s : V → Cell) (a : ∀ x, At G x (s x).base) (x : V)
    (ok : checkOne P q g β e w hit (steps miss (s x).base) (s x) = true) :
    term (shift P β w (Selection.width G)) (s x).base +
      (q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) +
      g*((degree G x:Int)+Reduction.bareDegree G x) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (cost (s x) (s y))) := by
  simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨inc,rt⟩,cl⟩,pri⟩,rates⟩,bound⟩ := ok
  have base := base_row f done part h p pr root (Int.le_refl _) (fun y => (s y).base) a x rt cl pri
  have charge := all_rates part slope low ub (fun y => (s y).base) a x (s x).rates rates
  unfold edge at charge
  have move := lift P (s x).base hit (steps miss (s x).base) inc ub
  have debt : (if 6 ≤ (s x).base.b then 0 else (q:Int)*(5-((s x).base.b:Int))) =
      (q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) := by
    rw [(a x).bare]
    by_cases y : high G x
    · have off := (part x).mpr y
      change 6 ≤ Reduction.bareDegree G x at y
      simp [y,keep,off]
    have on := Classical.byContradiction fun n => y ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at y
    simp [y,keep,on]
  rw [debt] at bound
  simp only [cost,Spend34.Sloped.cost,keep_ADD,total_add,(a x).deg,(a x).bare] at bound ⊢
  omega

theorem exclude (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G hit miss) (slope : PlainBound G hit)
    (low : e ≤ exc (J G)) (high : exc (J G) ≤ ehi)
    (lb : lo ≤ Selection.width G) (ub : Selection.width G ≤ w)
    (ok : Accepts e ehi lo w hit miss) : False := by
  obtain ⟨P,cells,q,g,β,hp⟩ := ok
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at hp
  obtain ⟨⟨⟨positive,dom⟩,one⟩,pairs⟩ := hp
  have part : Initial34.Partition G := by
    intro x
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G x
      rw [← p.pure x off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  have existsCell (x : V) : ∃ s ∈ cells, At G x s.base := by
    have list : (cells.map (fun c => c.base)).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers (P := {P with rows := cells.map (fun c => c.base)}) f stop p part list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsCell x)
  let r := fun x => (s x).base
  have mem (x) : s x ∈ cells := (Classical.choose_spec (existsCell x)).1
  have a (x) : At G x (r x) := (Classical.choose_spec (existsCell x)).2
  have total := Exterior41.total_le
    (fun x => priced f done part h p pr root slope low ub s a x (one _ (mem x)))
  rw [total_add,total_add,total_mul,total_mul,← debt_eq,
    term_total f h p part (shift P β w (Selection.width G)) r a] at total
  have bad := antisymm_total (G := G) (fun x y => cost (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have mark := intercept (a := 256+e) (b := 256+ehi) (x := 256+exc (J G)) (by omega) (by omega) P.m
  have debtPrice := Int.mul_le_mul_of_nonneg_left
    (Int.le_trans low (internal_le_debt f.free f.cap)) (Int.natCast_nonneg q)
  have width := interpolate lb ub ((P.w:Int)+g) β
  rw [Int.add_mul] at width
  simp only [Int.add_mul] at positive width
  simp only [shift] at total
  change 32*P.a + 35*(P.h + (β:Int)*(w-Selection.width G)) + P.m*(256+exc (J G)) +
    (P.w:Int)*Selection.width G + (q:Int)*debt G + g*Selection.width G ≤ _ at total
  omega

end Erdos151.Order67.Master.Spend35.Adaptive
