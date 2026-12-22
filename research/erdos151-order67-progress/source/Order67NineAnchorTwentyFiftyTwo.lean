import Order67FourFiveTwentyEdge64
import Order67NineAnchorNineteenTwentyDensity

/-! The order-20 residue excludes effective sum 51. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem residual_twenty_edges_ge_65 {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 65 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hFloor := residual_twenty_edges_ge_64 hG hGc
  have hEdges : G.edgeFinset.card = 64 := by omega
  exact four_five_twenty_edge64_impossible hG hGc hEdges (fun _ _ => residual_nineteen_edges_ge_57)

open Classical in
theorem nine_anchor_twenty_effective_ge_52 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 20) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hCount := nine_anchor_twenty_effective_fifty_one_edges_eq_64 hG hNo14 hI hLocal hSize hOrder (by omega)
  have hFloor := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_twenty_edges_ge_65)
  omega

end Erdos151.Order67
