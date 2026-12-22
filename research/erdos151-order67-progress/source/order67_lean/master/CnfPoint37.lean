import order67_lean.master.ConflictPoint37
import order67_lean.master.ConflictCapacity37

/-! Price all conflicts at a pure root against the internal bare
edges and the links of the low anchors. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host} {x : V} {lim : Int}

def hcap (b d : Nat) : Int := ((d:Int)-b-1)^2 / 4 + 1

def DemandBound (G : Host) : Prop :=
  ∀ x, Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12 →
    2*(demand (Reduction.bareDegree G x) (highBare G x) (noContact G x)
      (count (singles G x)-j G x) (j G x):Int) ≤ pairs G x (low G x) (low G x)

theorem cnf (f : Facts G) (p : Spend37.Exterior G) (a : Initial34.Partition G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G)
    (d : Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12) :
    (demand (Reduction.bareDegree G x) (highBare G x) (noContact G x)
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

end Erdos151.Order67.Master.Conflict37
