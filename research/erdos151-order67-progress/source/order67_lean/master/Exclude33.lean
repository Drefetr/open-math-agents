import order67_lean.master.Thin33
import order67_lean.master.PureExclude

/-! Eliminate 33 highs on a completed host. The two alternatives of
reach33 use the same critical order floor and the same comparison bounds. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem exclude33 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (floor : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 33) : False := by
  rcases reach33 f stop done h a.paths floor l.nine l.ten with thin|pure
  · exact exclude_thin f stop done h a.paths l.nine l.ten thin
  exact exclude_pure33 a l f stop done h pure

end Erdos151.Order67.Master
