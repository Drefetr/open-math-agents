import order67_lean.master.SlopeUse35

/-! Aggregate a single certificate over two intervals. The smallest
root multiplier recovers the width loss once at every high vertex. -/
namespace Erdos151.Order67.Master.Spend35.Sloped
open Reduction Exterior41 Lower33 LowerPrices PurePrices
open scoped Classical
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total base_row all_rates from order67_lean.master.SlopeUse35
variable {G : Host} {e ehi w lo g : Int} {hit miss q β : Nat} {P : Prices}

private def shift (P : Prices) (b : Nat) (u v : Int) : Prices :=
  { P with h := P.h + (b:Int)*(u-v) }

private theorem lift {u : Int} (P : Prices) (s : Row) (hit miss : Nat)
    (inc : 6 ≤ s.b → β ≤ s.root) (ub : u ≤ w) :
    term (shift P β w u) s + value hit miss u s ≤ term P s + value hit miss w s := by
  have d : value hit miss w s = value hit miss u s + (s.root:Int)*(w-u) := by
    simp only [value,Int.mul_sub]
    omega
  rw [d]
  simp only [term,shift]
  split
  · next high =>
      have := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (inc high)) (Int.sub_nonneg_of_le ub)
      omega
  have := Int.mul_nonneg (Int.natCast_nonneg s.root) (Int.sub_nonneg_of_le ub)
  omega

private theorem priced (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (h : Reduction.highCount G = 35) (p : Exterior G) (pr : PureRows G)
    (root : RootAt G hit miss) (slope : PlainBound G hit)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
    (s : V → Cell) (a : ∀ x, At G x (s x).base) (x : V)
    (ok : checkOne P q g β e w hit miss (s x) = true) :
    term (shift P β w (Selection.width G)) (s x).base +
      (q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) +
      g*((degree G x:Int)+Reduction.bareDegree G x) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (cost (s x) (s y))) := by
  simp only [checkOne,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨inc,rt⟩,cl⟩,pri⟩,rates⟩,bound⟩ := ok
  have base := base_row f done part h p pr root (Int.le_refl _) (fun y => (s y).base) a x rt cl pri
  have charge := all_rates part slope low ub (fun y => (s y).base) a x (s x).rates rates
  unfold edge at charge
  have move := lift P (s x).base hit miss inc ub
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

private theorem intercept {a x b : Int} (h : a ≤ x) (i : x ≤ b) (r : Int) :
    min (r*a) (r*b) ≤ r*x := by
  by_cases hr : 0 ≤ r
  · have := Int.mul_le_mul_of_nonneg_left h hr
    omega
  have := Int.mul_le_mul_of_nonneg_left i (show 0 ≤ -r by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  omega

private theorem interpolate {a x b : Int} (h : a ≤ x) (i : x ≤ b) (r t : Int) :
    min (r*a + 35*(t*(b-a))) (r*b) ≤ r*x + 35*(t*(b-x)) := by
  have := intercept h i (r-35*t)
  simp only [Int.sub_mul,Int.mul_sub,← Int.mul_assoc] at this ⊢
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

end Erdos151.Order67.Master.Spend35.Sloped
