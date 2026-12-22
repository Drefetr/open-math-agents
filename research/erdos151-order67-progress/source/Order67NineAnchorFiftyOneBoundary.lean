import Order67FourFiveEffective51Final
import Order67NineAnchorCertifiedRange
import Order67NineAnchorEighteenFiftyOneBoundary
import Order67NineAnchorNineteenTwentyDensity
import Order67NineAnchorSeventeenLargeLink
import Order67NineAnchorTwentyFiftyTwo
import Order67NineAnchorTwentyOneEffective52
import Order67NineAnchorTwentyThreeFiftyTwo
import Order67NineAnchorTwentyTwoDensity

/-! The two remaining physical configurations at effective sum 51 for nine anchors. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_effective_fifty_one_remaining_residues {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51) :
    let R := residue (G := G) I
    (R.card = 17 ∧ (G.induce (R : Set (Fin 67))).edgeFinset.card ≤ 42 ∧
      ∃ Q ⊆ R, Q.card = 12 ∧ (G.induce (Q : Set (Fin 67))).CliqueFree 3) ∨
    (R.card = 18 ∧ (G.induce (R : Set (Fin 67))).edgeFinset.card = 49) := by
  dsimp only
  obtain ⟨hLo, hHi⟩ := nine_anchor_residue_order_between_seventeen_and_twenty_four hG hNo14 hI hLocal hSize hEff
  by_cases h17 : (residue (G := G) I).card = 17
  · exact Or.inl ⟨h17, nine_anchor_seventeen_effective_fifty_one_edges_le_42 hG hNo14 hI hLocal hSize h17 hEff,
      nine_anchor_seventeen_effective51_triangle_free_twelve hG hNo14 hI hLocal hSize h17 hEff⟩
  by_cases h18 : (residue (G := G) I).card = 18
  · exact Or.inr ⟨h18, nine_anchor_eighteen_effective_fifty_one_edges_eq_49 hG hNo14 hI hLocal hSize h18 hEff⟩
  exfalso
  let r := (residue (G := G) I).card
  have hCases : r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 := by
    change 17 ≤ r at hLo
    change r ≤ 24 at hHi
    change r ≠ 17 at h17
    change r ≠ 18 at h18
    omega
  obtain h | h | h | h | h | h := hCases
  · have := nine_anchor_nineteen_effective_ge_52 hG hNo14 hI hLocal hSize h
    omega
  · have := nine_anchor_twenty_effective_ge_52 hG hNo14 hI hLocal hSize h
    omega
  · have := nine_anchor_twenty_one_effective_ge_52 hG hNo14 hI hLocal hSize h
    omega
  · have := nine_anchor_twenty_two_effective_ge_52 hG hNo14 hI hLocal hSize h
    omega
  · have := nine_anchor_twenty_three_effective_ge_52 hG hNo14 hI hLocal hSize h
    omega
  · have := nine_anchor_twenty_four_effective_ge_52 hG hNo14 hI hLocal hSize h
    omega

end Erdos151.Order67
