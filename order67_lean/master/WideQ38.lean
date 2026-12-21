import order67_lean.master.WideMass38

/-! The integral part of the available links can be rounded
separately at each low anchor before summing over a centre. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open Reduction Exterior41 LowerPrices PurePrices Conflict37
open scoped Classical
variable {G : Host} {x : V} {lim : Int}

theorem sharpCnf (f : Facts G) (p : Exterior G) (a : Initial34.Partition G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G)
    (d : Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12) :
    (demand (Reduction.bareDegree G x) (highBare G x) (noContact G x)
      (count (singles G x)-j G x) (j G x):Int) ≤ lim +
    neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (hcap (Reduction.bareDegree G y) (degree G y) - 1 -
        ((Reduction.bareDegree G y:Int)-highBare G y))) x := by
  have root := Spend38.high_pure p a x (show high G x by unfold high; omega)
  have price := Int.le_trans (bill x d) (capacity f.free root (Spend38.high_pure p a))
  have e : neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (linkPairs (marked G) y - 2*((Reduction.bareDegree G y:Int)-highBare G y))) x ≤
      2 * neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (hcap (Reduction.bareDegree G y) (degree G y) - 1 -
        ((Reduction.bareDegree G y:Int)-highBare G y))) x := by
    unfold neighbours
    rw [← total_mul]
    apply Exterior41.total_le
    intro y
    by_cases t : high G y
    · simp [t,keep]
    have a' : active G y := Classical.byContradiction fun n => t ((a y).mp n)
    have u := sharp_link f.free y a'
    have eq : hcap (Reduction.bareDegree G y) (degree G y) =
        ((degree (marked G) y : Int)-1)^2 / 4 + 1 := by
      unfold hcap
      rw [show (degree G y:Int)-Reduction.bareDegree G y = degree (marked G) y by
        have := degree_split G y; omega]
    have v : linkPairs (marked G) y = 2 * linkEdges (marked G) y := twice_edges _
    simp only [keep,if_pos t,eq]
    split <;> omega
  omega


noncomputable def rounded (G : Host) (y : V) : Int :=
  keep (¬ high G y) (-((12-(hcap (Reduction.bareDegree G y) (degree G y)-1) +
    ((Reduction.bareDegree G y:Int)-highBare G y))/4))

theorem wideQ (f : Facts G) (p : Exterior G) (a : Initial34.Partition G)
    (cap : B G ≤ 2*lim) (bill : DemandBound G)
    (d : Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12) :
    cutQ (Reduction.bareDegree G x) (highBare G x) (noContact G x)
      (count (singles G x)-j G x) (j G x) lim ≤
      neighbours (Selection.bareNet G) (rounded G) x := by
  have old := sharpCnf f p a cap bill d
  have le : neighbours (Selection.bareNet G) (fun y => keep (¬ high G y)
      (hcap (Reduction.bareDegree G y) (degree G y) - 1 -
        ((Reduction.bareDegree G y:Int)-highBare G y))) x ≤
      4*neighbours (Selection.bareNet G) (rounded G) x +
      12*((Reduction.bareDegree G x:Int)-highBare G x) := by
    rw [← low_mass]
    unfold neighbours
    rw [← total_mul,← total_mul,← total_add]
    apply total_le
    intro y
    unfold rounded keep
    simp only
    split_ifs <;> omega
  unfold cutQ
  omega

end Erdos151.Order67.Master.Spend38.Sloped.Wide
