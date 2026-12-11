import Order67ThirteenHighTwelveNoEightNoTenOneLowerFourCycles
import Order67ThirteenHighTwelveOneLowerThreeRows
import Order67ThirteenHighThirteenQEmpty

/-! Contacts on three four-cycles are limited by the three selected support rows. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem bareContacts_on_three_component_parts
    {G : SimpleGraph (Fin 67)} {P C₀ C₁ C₂ X : Finset (Fin 67)} {l : Fin 67}
    (hUnion : C₀ ∪ C₁ ∪ C₂ = P) (hX : X ⊆ P)
    (h01 : Disjoint C₀ C₁) (h02 : Disjoint C₀ C₂) (h12 : Disjoint C₁ C₂) :
    bareContacts G X l = bareContacts G (C₀ ∩ X) l + bareContacts G (C₁ ∩ X) l +
      bareContacts G (C₂ ∩ X) l := by
  have hx : (C₀ ∩ X) ∪ (C₁ ∩ X) ∪ (C₂ ∩ X) = X := by
    rw [← union_inter_distrib_right, ← union_inter_distrib_right, hUnion, inter_eq_right.mpr hX]
  have hd : Disjoint ((C₀ ∩ X) ∪ (C₁ ∩ X)) (C₂ ∩ X) :=
    (disjoint_union_left.mpr ⟨h02, h12⟩).mono (union_subset_union inter_subset_left inter_subset_left) inter_subset_left
  nth_rw 1 [← hx]
  rw [bareContacts_union_disjoint hd,
    bareContacts_union_disjoint (h01.mono inter_subset_left inter_subset_left)]

open Classical in
theorem four_component_low_contact_sides
    {G : SimpleGraph (Fin 67)} {P T C : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hTP : T ⊆ P) (hTind : G.IsIndepSet T) (hT6 : T.card = 6)
    (hCP : C ⊆ P) (hClosed : ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C) (hC4 : C.card = 4)
    (l : Fin 67) :
    (bareContacts G (C ∩ T) l = 0 ∨ bareContacts G (C \ T) l = 0) ∧
    bareContacts G (C ∩ T) l + bareContacts G (C \ T) l ≤ 2 := by
  have hSide : bareContacts G (C ∩ T) l = 0 ∨ bareContacts G (C \ T) l = 0 := by
    by_contra! hn
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < ((C ∩ T).filter (Bare G l)).card from Nat.pos_of_ne_zero hn.1)
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < ((C \ T).filter (Bare G l)).card from Nat.pos_of_ne_zero hn.2)
    obtain ⟨hxS, hlx⟩ := mem_filter.mp hx
    obtain ⟨hxC, hxT⟩ := mem_inter.mp hxS
    obtain ⟨hyS, hly⟩ := mem_filter.mp hy
    have hRow := regular_four_component_row hP hDeg hTP hTind hT6 hCP hClosed hC4 hxC
    rw [if_pos hxT] at hRow
    have hxy := (mem_filter.mp (hRow.symm ▸ hyS)).2
    exact hxy.2 ⟨l, hlx.1, hly.1⟩
  have hBal := regular_closed_support_balance hP hDeg hTP hTind hT6 hCP hClosed
  have hPart := card_sdiff_add_card_inter C T
  have hL : bareContacts G (C ∩ T) l ≤ (C ∩ T).card := card_filter_le _ _
  have hR : bareContacts G (C \ T) l ≤ (C \ T).card := card_filter_le _ _
  exact ⟨hSide, by rcases hSide with h | h <;> omega⟩

#print axioms bareContacts_on_three_component_parts
#print axioms four_component_low_contact_sides
end Erdos151.Order67.RankTwelveCrossing
