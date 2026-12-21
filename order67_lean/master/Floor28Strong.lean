import order67_lean.master.Relaxed28Chart
import order67_lean.master.Floor28
import order67_lean.master.Floor29Small

/-! The excess at order 28 is even. Excluding 18 and 20 in succession
raises the individual witness floor to 22 independently of the exterior. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33

theorem floor28_strong {G Q : Host} (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28) : 22 ≤ exc Q := by
  have lo := floor28 a f w n
  have parity := LowerDensity.even_exc Q
  by_cases e : exc Q = 20
  · apply False.elim
    refine exclude20at28or29 a f w (.inl n) e ?_
    exact fun _ _ _ hg _ hm c fc => Relaxed28.accepted a f w n e hg hm c fc
  omega

end Erdos151.Order67.Master
