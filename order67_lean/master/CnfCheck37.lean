import order67_lean.master.CnfUse37

/-! Sum the conflict and comparison prices. Every bare edge pays
the two charges corresponding to its endpoints. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Conflict
open Reduction Exterior41 Lower33 LowerPrices PurePrices Conflict37
open scoped Classical
open private keep_ADD from order67_lean.master.PurePrices
open private covers term_total base_row all_rates from order67_lean.master.SlopeUse37
variable {G : Host} {e w g lim target : Int} {q z : Nat} {P : Prices}

private theorem priced (f : Facts G) (done : Complete G) (part : Initial34.Partition G)
    (h : Reduction.highCount G = 37) (p : Exterior G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G) (double : Busy.CapDoubles G 7)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (low : e ≤ exc (J G)) (ub : Selection.width G ≤ w)
    (s : V → Line) (a : ∀ x, At G x (s x).c.base) (x : V)
    (ok : entry P q z g e w lim (s x) = true) :
    term P (s x).c.base +
      ((q:Int)*keep (active G x) (5-(Reduction.bareDegree G x:Int)) +
       (z:Int)*keep (¬ high G x) ((Reduction.bareDegree G x:Int)-highBare G x)) +
      g*((degree G x:Int)+Reduction.bareDegree G x) ≤
      Exterior41.total (fun y => keep (Reduction.Bare G x y) (arc (s x) (s y))) := by
  simp only [entry,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨rt,cl⟩,pri⟩,rates⟩,sched⟩,bound⟩ := ok
  have base := base_row f done part h p pr root ub (fun y => (s y).c.base) a x rt cl pri
  have charge := all_rates part slope low ub (fun y => (s y).c.base) a x (s x).c.rates rates
  unfold edge at charge
  rw [(a x).bare,(a x).high] at sched
  have price := measure f p h part done pr cap bill double x (s x).r sched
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

theorem exclude {d : Int} (double : Busy.CapDoubles G 7)
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (p : Exterior G) (pr : PureRows G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G)
    (root : RootAt G 1 1) (slope : PlainBound G 1)
    (he : exc (J G) = e) (hw : Selection.width G = w) (hd : d ≤ debt G)
    (ok : Accepts e w d lim target) : B G < 2*target := by
  by_contra bad
  obtain ⟨P,ls,q,z,g,hp⟩ := ok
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
    (fun x => priced f done part h p pr cap bill double root slope he.ge hw.le s a x (one _ (mem x)))
  rw [total_add,total_add,total_add,total_mul,total_mul,total_mul,← debt_eq,
    term_total f h p part P r a,he] at total
  change 30*P.a + 37*P.h + P.m*(240+e) + (P.w:Int)*Selection.width G +
    ((q:Int)*debt G + (z:Int)*B G) + g*Selection.width G ≤ _ at total
  rw [hw] at total
  have ub := antisymm_total (G := G) (fun x y => arc (s x) (s y))
    (fun x y => pairs _ (mem x) _ (mem y))
  have debtPrice := Int.mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg q)
  have barePrice := Int.mul_le_mul_of_nonneg_left (show 2*target ≤ B G by omega) (Int.natCast_nonneg z)
  rw [Int.add_mul] at positive
  omega

end Erdos151.Order67.Master.Spend37.Sloped.Conflict
