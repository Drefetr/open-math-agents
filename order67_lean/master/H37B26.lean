import order67_lean.master.H37BCap
import order67_lean.master.H37B26x1380
import order67_lean.master.H37B26x1742

/-! Bound the ordered internal bare count at excess 26. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices Lower33 Spend37.Sloped.BarePrice
variable {G : Host}

theorem b26 (a : Local) (l : Lower) (f : Facts G) (p : Spend37.Exterior G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (e : exc (J G) = 26) : B G ≤ 30 := by
  apply bcap (cap := 32) a l f p stop done h fl e (by decide) _ (by decide)
  intro w lo hi
  by_cases b0 : w ≤ 1380
  · exact ⟨0,1380,by omega,by omega,chargeB26x1380⟩
  exact ⟨1380,1742,by omega,by omega,chargeB26x1742⟩

end Erdos151.Order67.Master.Conflict37
