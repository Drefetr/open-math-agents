import order67_lean.master.ConflictPoint38
import order67_lean.master.CnfBill37

/-! The size-independent conflict demand also applies here. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 LowerPrices Conflict37
open scoped Classical
open private eleven_count twelve_count from order67_lean.master.CnfBill37
variable {G : Host} {x : V} {lim : Int}

theorem cnf (f : Facts G) (p : Spend38.Exterior G) (a : Initial34.Partition G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G)
    (d : Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12) :
    (Conflict37.demand (Reduction.bareDegree G x) (highBare G x) (noContact G x)
      (count (singles G x)-j G x) (j G x):Int) ≤ lim +
    neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (hcap (Reduction.bareDegree G y) (degree G y) -
        ((Reduction.bareDegree G y:Int)-highBare G y))) x := by
  have root := high_pure p a x (show high G x by unfold high; omega)
  have price := Int.le_trans (bill x d) (capacity f.free root (high_pure p a))
  have e : neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (linkPairs (marked G) y - 2*((Reduction.bareDegree G y:Int)-highBare G y))) x ≤
      2 * neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (hcap (Reduction.bareDegree G y) (degree G y) -
        ((Reduction.bareDegree G y:Int)-highBare G y))) x := by
    unfold neighbours
    rw [← total_mul]
    apply Exterior41.total_le
    intro y
    by_cases t : high G y
    · simp [t,keep]
    have a' : active G y := Classical.byContradiction fun n => t ((a y).mp n)
    have u := link_upper_active f.free y a'
    have eq : hcap (Reduction.bareDegree G y) (degree G y) =
        ((degree (marked G) y : Int)-1)^2 / 4 + 1 := by
      unfold hcap
      rw [show (degree G y:Int)-Reduction.bareDegree G y = degree (marked G) y by
        have := degree_split G y; omega]
    have v : linkPairs (marked G) y = 2 * linkEdges (marked G) y := twice_edges _
    simp only [keep,if_pos t,eq]
    split <;> omega
  omega

theorem demand_bound (f : Facts G) (p : Spend38.Exterior G) (done : Complete G)
    (a : Initial34.Partition G) (pr : PureRows G) : DemandBound G := by
  intro x d
  have hi : high G x := by unfold high; omega
  have pure := high_pure p a x hi
  let k := kc (Reduction.bareDegree G x) (highBare G x) (count (singles G x)-j G x) (j G x)
  let m := mc (Reduction.bareDegree G x) (highBare G x) (count (singles G x)-j G x) (j G x)
  rcases d with d|d
  · have cost := cnf11 f pure d (zero_low done pure (high_pure p a)) (k := k) (m := m)
      (Nat.le_refl _) (Nat.le_refl _)
    have z := (pr x pure (by omega)).zero11 d
    apply Int.le_trans _ cost
    simp only [Conflict37.demand,if_pos d]
    exact eleven_count _ _ _ z
  have cost := twelve f.cap done pure (high_pure p a) d
  have n : k ≤ count (doubles G x) := excessDouble12 pure d f.cap
  apply Int.le_trans _ cost
  simp only [Conflict37.demand,if_neg (show Reduction.bareDegree G x ≠ 11 by omega)]
  exact twelve_count _ _ _ n

end Erdos151.Order67.Master.Spend38
