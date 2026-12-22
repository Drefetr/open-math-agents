import Order67FourFiveEighteenRupVerifiedDensity
import Order67NineAnchorSmallEffectiveReduction

/-! The order-eighteen effective-51 residue would attain exactly 49 edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_eighteen_effective_fifty_one_edges_eq_49 {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 18)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 49 := by
  have hUpper := nine_anchor_eighteen_effective_fifty_one_edges_le_49 hG hNo14 hI hLocal hSize hOrder hEff
  have hLower := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_eighteen_edges_ge_49)
  omega

end Erdos151.Order67
