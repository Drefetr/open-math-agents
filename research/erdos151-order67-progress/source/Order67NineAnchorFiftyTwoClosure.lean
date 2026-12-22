import Order67NineAnchorFiftyOneBoundary

/-! Assemble a local nine-anchor bound from the two remaining residue orders. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem nine_anchor_effective_ge_52_of_small_residue_bounds
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (h17 : (residue (G := G) I).card = 17 → 52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2)
    (h18 : (residue (G := G) I).card = 18 → 52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hEff
  obtain ⟨hOrder, _, _⟩ | ⟨hOrder, _⟩ := nine_anchor_effective_fifty_one_remaining_residues
    hG hNo14 hI hLocal hSize (by omega)
  · exact (Nat.not_le_of_gt hEff) (h17 hOrder)
  · exact (Nat.not_le_of_gt hEff) (h18 hOrder)

end Erdos151.Order67
