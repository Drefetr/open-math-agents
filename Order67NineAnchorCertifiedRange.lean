import Order67NineAnchorEnhancedWalker
import Order67NineAnchorSmallOrderBound
import Order67ResidualFifteenFortyNineTripleCertificate
import Order67ResidualSixteenCheckedCached

/-! Assemble the verified density inputs for the local nine-anchor residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem residual_twenty_four_edges_ge_101 {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 101 ≤ G.edgeFinset.card :=
  residual_twenty_four_edges_ge_101_of_enhanced_walker hG hGc
    (fun _ _ => residual_fifteen_edges_ge_50) (fun _ _ => residual_sixteen_edges_ge_60)

theorem nine_anchor_residue_order_between_seventeen_and_twenty_four {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    17 ≤ (residue (G := G) I).card ∧ (residue (G := G) I).card ≤ 24 :=
  ⟨nine_anchor_residue_order_ge_seventeen hG hNo14 hI hLocal hSize hPack,
    nine_anchor_residue_order_le_twenty_four_of_enhanced_walker hG hNo14 hI hLocal hSize hPack
      (fun _ _ => residual_fifteen_edges_ge_50) (fun _ _ => residual_sixteen_edges_ge_60)⟩

end Erdos151.Order67
