import order67_lean.master.CnfUse38

/-! Sum the conflict and comparison prices. Every bare edge pays
the two charges corresponding to its endpoints. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Conflict
open Reduction Exterior41 Lower33 LowerPrices PurePrices Conflict37
open scoped Classical
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total base_row all_rates from order67_lean.master.SlopeUse38
variable {G : Host} {e ehi lo w g lim target : Int} {q z β : Nat} {P : Prices}

private def shift (P : Prices) (b : Nat) (u v : Int) : Prices :=
  { P with h := P.h + (b:Int)*(u-v) }

private theorem lift (m : Nat) {u : Int} (P : Prices) (s : Row) (hit miss : Nat)
    (inc : 6 ≤ s.b → β ≤ s.root) (ub : u ≤ w) :
    term (shift P β w u) s + value m hit miss u s ≤ term P s + value m hit miss w s := by
  have d : value m hit miss w s = value m hit miss u s + (s.root:Int)*(w-u) := by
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
    (p : Exterior G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G) (double : Busy.CapDoubles G 7)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
    (s : V → Line) (a : ∀ x, At G x (s x).c.base) (x : V)
    (ok : entry (supportSize G) (Reduction.highCount G) P q z β g e w lim (s x) = true) :
    term (shift P β w (Selection.width G)) (s x).c.base +
      ((q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) +
       (z:Int)*keep (¬ high G x) ((Reduction.bareDegree G x:Int)-highBare G x)) +
      g*((degree G x:Int)+Reduction.bareDegree G x) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (arc (s x) (s y))) := by
  simp only [entry,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨inc,rt⟩,cl⟩,pri⟩,rates⟩,sched⟩,bound⟩ := ok
  have base := base_row f done part p pr root (Int.le_refl _) (fun y => (s y).c.base) a x rt cl pri
  have charge := all_rates part slope low ub (fun y => (s y).c.base) a x (s x).c.rates rates
  unfold edge at charge
  rw [(a x).bare,(a x).high] at sched
  have price := measure f p part done pr cap bill double x (s x).r sched
  have move := lift (Reduction.highCount G) P (s x).c.base 1 1 inc ub
  have debt : (if 6 ≤ (s x).c.base.b then 0 else (q:Int)*(5-((s x).c.base.b:Int)) +
      (z:Int)*(((s x).c.base.b:Int)-(s x).c.base.t)) =
      (q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) +
      (z:Int)*keep (¬ high G x) ((Reduction.bareDegree G x:Int)-highBare G x) := by
    rw [(a x).bare,(a x).high]
    by_cases y : high G x
    · have off := (part x).mpr y
      change 6 ≤ Reduction.bareDegree G x at y
      simp [y,keep,off,high]
    have on := Classical.byContradiction fun n => y ((part x).mp n)
    change ¬ 6 ≤ Reduction.bareDegree G x at y
    simp [y,keep,on,high]
  rw [debt] at bound
  have ds (y : V) := (a y).deg
  have bs (y : V) := (a y).bare
  have ts (y : V) := (a y).high
  simp only [arc,cost,Spend34.Sloped.cost,keep_ADD,total_add,ds,bs,ts] at bound ⊢
  omega

private theorem intercept {a x b : Int} (h : a ≤ x) (i : x ≤ b) (r : Int) :
    min (r*a) (r*b) ≤ r*x := by
  by_cases hr : 0 ≤ r
  · have := Int.mul_le_mul_of_nonneg_left h hr
    omega
  have := Int.mul_le_mul_of_nonneg_left i (show 0 ≤ -r by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  omega

private theorem interpolate {a x b : Int} (h : a ≤ x) (i : x ≤ b) (r t m : Int) :
    min (r*a + m*(t*(b-a))) (r*b) ≤ r*x + m*(t*(b-x)) := by
  have := intercept h i (r-m*t)
  simp only [Int.sub_mul,Int.mul_sub,← Int.mul_assoc] at this ⊢
  omega

theorem exclude {d : Int} (double : Busy.CapDoubles G 7)
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (p : Exterior G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : e ≤ exc (J G)) (hi : exc (J G) ≤ ehi)
    (lb : lo ≤ Selection.width G) (hw : Selection.width G ≤ w) (hd : d ≤ debt G)
    (ok : Accepts (supportSize G) (Reduction.highCount G) e ehi lo w d lim target) : B G < 2*target := by
  by_contra bad
  obtain ⟨P,ls,q,z,β,g,hp⟩ := ok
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
  have existsLine (x : V) : ∃ s ∈ ls, At G x s.c.base := by
    have list : (ls.map (fun c => c.c.base)).map Row.tag = tags := by rw [List.map_map]; exact dom
    obtain ⟨r,mem,atRow⟩ := covers (P := {P with rows := ls.map (fun c => c.c.base)}) f stop p part list x
    obtain ⟨s,inS,rfl⟩ := List.mem_map.mp mem
    exact ⟨s,inS,atRow⟩
  let s := fun x => Classical.choose (existsLine x)
  let r := fun x => (s x).c.base
  have mem (x) : s x ∈ ls := (Classical.choose_spec (existsLine x)).1
  have a (x) : At G x (r x) := (Classical.choose_spec (existsLine x)).2
  have total := Exterior41.total_le
    (fun x => priced f done part p pr cap bill double root slope he hw s a x (one _ (mem x)))
  rw [total_add,total_add,total_add,total_mul,total_mul,total_mul,← debt_eq,
    term_total f p part (shift P β w (Selection.width G)) r a] at total
  change (supportSize G:Int)*P.a + (Reduction.highCount G:Int)*(P.h + (β:Int)*(w-Selection.width G)) +
    P.m*(8*(supportSize G:Int)+exc (J G)) + (P.w:Int)*Selection.width G +
    ((q:Int)*debt G + (z:Int)*B G) + g*Selection.width G ≤ _ at total
  have mark := intercept (a := 8*(supportSize G:Int)+e) (b := 8*(supportSize G:Int)+ehi)
    (x := 8*(supportSize G:Int)+exc (J G)) (by omega) (by omega) P.m
  have width := interpolate lb hw ((P.w:Int)+g) β (Reduction.highCount G)
  rw [Int.add_mul] at width
  rw [Int.mul_add (Reduction.highCount G:Int)] at total
  have ub := antisymm_total (G := G) (fun x y => arc (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have debtPrice := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg q)
  have barePrice := Int.mul_le_mul_of_nonneg_left (show 2*target ≤ B G by omega) (Int.natCast_nonneg z)
  simp only [Int.add_mul] at positive width
  omega

end Erdos151.Order67.Master.Spend38.Sloped.Conflict
