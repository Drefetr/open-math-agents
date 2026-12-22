import Order67NineAnchorCertifiedRange
import Order67NineAnchorSeventeen
import Order67NineAnchorEighteen
import Order67NineAnchorNineteenReduction
import Order67NineAnchorHighEffective51

/-! Effective sum fifty can only occur at residue orders twenty through twenty-three. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem nine_anchor_eighteen_effective_ge_51 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 18) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  nine_anchor_eighteen_effective_ge_51_of_fifteen_density hG hNo14 hI hLocal hSize hOrder
    (fun _ _ => residual_fifteen_edges_ge_50)

theorem nine_anchor_twenty_four_effective_ge_51 {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 24) :
    51 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  have hEdge := nine_anchor_actual_residue_edge_floor hG hNo14 hI hSize hOrder
    (fun _ _ => residual_twenty_four_edges_ge_101)
  exact nine_anchor_high_effective_ge_51_of_density hG hNo14 hI hLocal hSize (by omega) (by omega)
    (by simpa [hOrder] using hEdge)

theorem nine_anchor_effective_fifty_residue_range {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 50) :
    20 ≤ (residue (G := G) I).card ∧ (residue (G := G) I).card ≤ 23 := by
  obtain ⟨hLow, hHigh⟩ := nine_anchor_residue_order_between_seventeen_and_twenty_four
    hG hNo14 hI hLocal hSize (hPack.trans (by decide))
  constructor
  · by_contra! hSmall
    by_cases h17 : (residue (G := G) I).card = 17
    · have h := nine_anchor_seventeen_effective_ge_51 hG hNo14 hI hLocal hSize h17
      omega
    by_cases h18 : (residue (G := G) I).card = 18
    · have h := nine_anchor_eighteen_effective_ge_51 hG hNo14 hI hLocal hSize h18
      omega
    have h19 : (residue (G := G) I).card = 19 := by omega
    have h := nine_anchor_nineteen_effective_ge_51 hG hNo14 hI hLocal hSize h19
    omega
  · by_contra! hLarge
    have h24 : (residue (G := G) I).card = 24 := by omega
    have h := nine_anchor_twenty_four_effective_ge_51 hG hNo14 hI hLocal hSize h24
    omega

end Erdos151.Order67
