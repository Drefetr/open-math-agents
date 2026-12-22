import Order67NineAnchorEffectiveFiftyRange
import Order67NineAnchorTwenty
import Order67NineAnchorTwentyOneTwo
import Order67NineAnchorTwentyThree
import Order67FourFiveSparseMiddleMinimumDegree

/-! Every local independent nine-set has effective bare-contact sum at least fifty-one. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem effective_floor_at_local_nine_ge_fifty_one {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hSmall
  have hEff : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 50 := by omega
  obtain ⟨hLow, hHigh⟩ := nine_anchor_effective_fifty_residue_range hG hNo14 hI hLocal hSize hEff
  have hCases : (residue (G := G) I).card = 20 ∨ (residue (G := G) I).card = 21 ∨
      (residue (G := G) I).card = 22 ∨ (residue (G := G) I).card = 23 := by omega
  have hFloor : 51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
    rcases hCases with h20 | h21 | h22 | h23
    · exact nine_anchor_twenty_effective_ge_51 hG hNo14 hI hLocal hSize h20
    · exact nine_anchor_twenty_one_effective_ge_51_of_sparse_degrees hG hNo14 hI hLocal hSize h21
        (fun B d hB hBc hE => @sparse_twenty_one_min_degree_ge_five B d hB hBc hE)
        (fun B d hB hBc hE => @sparse_twenty_one_min_degree_ge_six B d hB hBc hE)
    · exact nine_anchor_twenty_two_effective_ge_51_of_sparse_degrees hG hNo14 hI hLocal hSize h22
        (fun B d hB hBc hE => @sparse_twenty_two_min_degree_ge_six B d hB hBc hE)
    · exact nine_anchor_twenty_three_effective_ge_51 hG hNo14 hI hLocal hSize h23
  omega

end Erdos151.Order67
