import Order67FourFiveTwentyOneEdge73Exclusion
import Order67NineAnchorTwentyOneFiftyTwoReduction

/-! The 74-edge floor closes the nine-anchor order-21 effective budget. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_twenty_one_effective_ge_52
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 21) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hCap := nine_anchor_twenty_one_effective_fifty_one_edge_cap
    hG hNo14 hI hLocal hSize hOrder (by omega)
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  have hFloor := four_five_twenty_one_edges_ge_74 hB hBc
  rw [iso.card_edgeFinset_eq] at hFloor
  omega

end Erdos151.Order67
