import order67_lean.master.TrialBound34
import order67_lean.master.CutFive
import order67_lean.master.SecFinal

/-! Eliminate all the positive crossing cases before admitting a trial row. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem enter34 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34) (fl : WitnessCore.OrderFloor G 28) :
    Trial34 G := by
  obtain ⟨e,db⟩ := bounded34 a l f stop done h fl
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w)
  have few : crossing G ≤ 7 := Int.le_of_not_gt fun x =>
    exclude_many34 f stop done h a.paths l.nine l.ten size e (by omega)
  exact trial34 a l f stop done h e db (cut_zero34 a l f stop done h e few)

end Erdos151.Order67.Master
