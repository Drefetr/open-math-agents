import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A two-point link must occur at two distinct anchors. Combined with the
singleton links, the anchor fibres pay for every point of the covered residue. -/
namespace Erdos151.Order67

open Finset

theorem repeated_pairs_cover_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (R : Finset β) (L : α → Finset β)
    (cover : ∀ x ∈ R, ∃ a ∈ A, x ∈ L a)
    (size : ∀ a ∈ A, (L a).card ≤ 2)
    (pair : ∀ a ∈ A, (L a).card = 2 → ∃ b ∈ A, b ≠ a ∧ L b = L a) :
    R.card ≤ A.card := by
  have sub : R ⊆ (A.image L).biUnion id := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := cover x hx
    exact mem_biUnion.mpr ⟨L a, mem_image_of_mem L ha, hxa⟩
  calc
    R.card ≤ ((A.image L).biUnion id).card := card_le_card sub
    _ ≤ ∑ T ∈ A.image L, T.card := card_biUnion_le
    _ ≤ ∑ T ∈ A.image L, (A.filter fun a => L a = T).card := by
      apply sum_le_sum
      intro T hT
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hT
      have ha' : a ∈ A.filter (fun b => L b = L a) := mem_filter.mpr ⟨ha, rfl⟩
      by_cases ht : (L a).card = 2
      · obtain ⟨b, hb, hba, heq⟩ := pair a ha ht
        have hb' : b ∈ A.filter (fun b => L b = L a) := mem_filter.mpr ⟨hb, heq⟩
        exact ht ▸ one_lt_card.mpr ⟨b, hb', a, ha', hba⟩
      · have := size a ha
        have : 0 < (A.filter fun b => L b = L a).card := card_pos.mpr ⟨a, ha'⟩
        omega
    _ = A.card := (card_eq_sum_card_image L A).symm

end Erdos151.Order67
