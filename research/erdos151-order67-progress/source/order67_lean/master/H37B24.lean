import order67_lean.master.H37BCap
import order67_lean.master.H37B24x1368
import order67_lean.master.H37B24x1374
import order67_lean.master.H37B24x1380
import order67_lean.master.H37B24x1742

/-! Bound the ordered internal bare count at excess 24. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices Lower33 Spend37.Sloped.BarePrice
variable {G : Host}

theorem b24 (a : Local) (l : Lower) (f : Facts G) (p : Spend37.Exterior G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (e : exc (J G) = 24) : B G ≤ 32 := by
  apply bcap (cap := 34) a l f p stop done h fl e (by decide) _ (by decide)
  intro w lo hi
  by_cases b0 : w ≤ 1368
  · exact ⟨0,1368,by omega,by omega,chargeB24x1368⟩
  by_cases b1 : w ≤ 1374
  · exact ⟨1368,1374,by omega,by omega,chargeB24x1374⟩
  by_cases b2 : w ≤ 1380
  · exact ⟨1374,1380,by omega,by omega,chargeB24x1380⟩
  exact ⟨1380,1742,by omega,by omega,chargeB24x1742⟩

end Erdos151.Order67.Master.Conflict37
