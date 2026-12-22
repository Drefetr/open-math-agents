import Order67FourFiveDensityTwentyFourTight
import Order67NineAnchorEnhancedWalker

/-! The unconditional 103-edge floor for order twenty-four. -/
namespace Erdos151.Order67

open Finset SimpleGraph

theorem residual_twenty_four_edges_ge_103 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 103 ≤ G.edgeFinset.card := by
  apply residual_twenty_four_edges_ge_103_tight hG hGc
  exact residual_twenty_four_edges_ge_101_of_enhanced_walker hG hGc
    (fun _ _ => residual_fifteen_edges_ge_50) (fun _ _ => residual_sixteen_edges_ge_60)

end Erdos151.Order67
