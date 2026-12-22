import Order67NineAnchorDensityTwentyFour
import Order67ResidualFifteenTripleCertificate

/-! Discharge the order-fifteen premise in the order-24 Walker bound. -/
namespace Erdos151.Order67

open SimpleGraph

theorem residual_twenty_four_edges_ge_98 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 98 ≤ G.edgeFinset.card :=
  residual_twenty_four_edges_ge_98_of_fifteen_density49 hG hGc (fun _ _ => residual_fifteen_edges_ge_49)

end Erdos151.Order67
