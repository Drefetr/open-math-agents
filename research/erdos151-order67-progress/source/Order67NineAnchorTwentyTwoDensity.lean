import Order67FourFiveTwentyTwoEdge83Exclusion
import Order67NineAnchorTwentyTwoFiftyTwoReduction

/-! The checked 84-edge floor excludes effective sum 51 at residue order 22. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_twenty_two_effective_ge_52 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 22) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hUpper := nine_anchor_twenty_two_effective_fifty_one_edge_cap hG hNo14 hI hLocal hSize hOrder (by omega)
  have hLower := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => four_five_twenty_two_edges_ge_84)
  omega

end Erdos151.Order67
