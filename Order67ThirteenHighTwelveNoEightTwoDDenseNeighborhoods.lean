import Order67ThirteenHighTwelveNoEightTwoDTwoPSelectedACap

/-! Two dense D-neighborhoods meet and leave at most one uncovered A. -/
namespace Erdos151.Order67
open Finset

open Classical in
theorem two_d_dense_neighborhoods_meet_cover
    {α : Type*} [DecidableEq α] (B Nq Ns : Finset α)
    (hq : Nq ⊆ B) (hs : Ns ⊆ B)
    (hMeet : B.card < Nq.card + Ns.card)
    (hCover : B.card ≤ Nq.card + 1 ∨ B.card ≤ Ns.card + 1) :
    (∃ a, a ∈ Nq ∧ a ∈ Ns) ∧ (B \ (Nq ∪ Ns)).card ≤ 1 := by
  have hUnionSub : Nq ∪ Ns ⊆ B := union_subset hq hs
  have hUnion := card_le_card hUnionSub
  have hCard := card_union_add_card_inter Nq Ns
  have hPos : 0 < (Nq ∩ Ns).card := by omega
  obtain ⟨a, ha⟩ := card_pos.mp hPos
  refine ⟨⟨a, (mem_inter.mp ha).1, (mem_inter.mp ha).2⟩, ?_⟩
  have hNq : Nq.card ≤ (Nq ∪ Ns).card := card_le_card subset_union_left
  have hNs : Ns.card ≤ (Nq ∪ Ns).card := card_le_card subset_union_right
  rw [card_sdiff_of_subset hUnionSub]
  rcases hCover with h | h <;> omega

#print axioms two_d_dense_neighborhoods_meet_cover
end Erdos151.Order67
