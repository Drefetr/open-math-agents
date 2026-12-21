import order67_lean.master.FrontGrid37
import order67_lean.master.Prices37E22Front
import order67_lean.master.Range36

/-! The individual excess floor leaves no more than one further
deletion at a pure root. Apply the exterior comparison to the full
range of orders and the four remaining internal excess values. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem verified :
    frontGrid37 p37_e22Front p37_e22FrontRoot p37_e22FrontExterior = true := by
  decide +kernel

theorem front_bound37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (eq : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (lo : 22 ≤ exc (J G)) (hi : exc (J G) ≤ 28) (db : debt G ≤ 57)
    (many : 8 ≤ crossing G) :
    count (exposed G) ≤ 6 ∧
    debt G + 2 * (count (exposed G) : Int) + 3*((supportSize G : Int)-28) ≤ 53 := by
  have ex (Q : Host) (w : Witness G Q) : 22 ≤ exc Q := by
    have := f.top
    have : order Q ≤ supportSize G := WitnessCore.order_le_supportSize w
    exact individual22 a f w (fl Q w) (by omega)
  exact front_price37 f stop done eq fl a.paths l ex lo hi db many
    p37_e22Front_checked p37_e22Front_private (by rw [p37_e22Front_upper]; decide) verified

theorem front_size37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (eq : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (lo : 22 ≤ exc (J G)) (hi : exc (J G) ≤ 28) (db : debt G ≤ 57)
    (many : 8 ≤ crossing G) : count (exposed G) ≤ 6 :=
  (front_bound37 a l f stop done eq fl lo hi db many).1

end Erdos151.Order67.Master
