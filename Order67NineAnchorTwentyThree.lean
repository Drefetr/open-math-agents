import Order67FourFiveDensityTwentyThreeTight
import Order67NineAnchorHighEffective51
import Order67ResidualFifteenFortyNineTripleCertificate
import Order67ResidualSixteenCheckedCached

/-! The unconditional order-23 density and nine-anchor exclusion. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem residual_twenty_three_edges_ge_93 {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 93 ≤ G.edgeFinset.card :=
  residual_twenty_three_edges_ge_93_tight hG hGc
    (fun _ _ => residual_fifteen_edges_ge_50) (fun _ _ => residual_sixteen_edges_ge_60)

theorem nine_anchor_twenty_three_effective_ge_51 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 23) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  have hEdge := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_twenty_three_edges_ge_93)
  exact nine_anchor_high_effective_ge_51_of_density hG hNo14 hI hLocal hSize (by omega) (by omega)
    (by simpa [hOrder] using hEdge)

end Erdos151.Order67
