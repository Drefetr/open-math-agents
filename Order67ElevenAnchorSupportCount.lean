import Order67ElevenAnchorSixSix

/-! Count the ordinary supports of forced residue edges. -/
namespace Erdos151.Order67

open Finset
open scoped BigOperators

private theorem support_count_reindex {V W : Type*} (edges : Finset W) (anchors : Finset V)
    (covers : W → V → Prop) [DecidableRel covers] :
    (∑ e ∈ edges, (anchors.filter (covers e)).card) =
      ∑ a ∈ anchors, (edges.filter (fun e => covers e a)).card := by
  simp only [card_eq_sum_ones, sum_filter]
  exact sum_comm

/-- Each edge must use a small support or two medium supports. The small
supports can meet two edges each and the medium supports can meet one. -/
theorem forced_edge_support_count {V W : Type*} (edges : Finset W) (small medium : Finset V)
    (covers : W → V → Prop) [DecidableRel covers]
    (hCover : ∀ e ∈ edges,
      (∃ a ∈ small, covers e a) ∨
        (∃ a ∈ medium, ∃ b ∈ medium, a ≠ b ∧ covers e a ∧ covers e b))
    (hSmall : ∀ a ∈ small, (edges.filter (fun e => covers e a)).card ≤ 2)
    (hMedium : ∀ a ∈ medium, (edges.filter (fun e => covers e a)).card ≤ 1) :
    2 * edges.card ≤ 4 * small.card + medium.card := by
  have hEdge (e : W) (he : e ∈ edges) :
      2 ≤ 2 * (small.filter (covers e)).card + (medium.filter (covers e)).card := by
    rcases hCover e he with ⟨a, ha, hca⟩ | ⟨a, ha, b, hb, hne, hca, hcb⟩
    · have h : 0 < (small.filter (covers e)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hca⟩⟩
      omega
    · have h : 1 < (medium.filter (covers e)).card := one_lt_card.mpr
        ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hne⟩
      omega
  calc
    2 * edges.card = ∑ _e ∈ edges, (2 : Nat) := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ edges, (2 * (small.filter (covers e)).card + (medium.filter (covers e)).card) :=
      sum_le_sum hEdge
    _ = (∑ a ∈ small, 2 * (edges.filter (fun e => covers e a)).card) +
          (∑ a ∈ medium, (edges.filter (fun e => covers e a)).card) := by
      rw [sum_add_distrib, ← mul_sum, support_count_reindex edges small covers,
        support_count_reindex edges medium covers, mul_sum]
    _ ≤ (∑ _a ∈ small, (4 : Nat)) + (∑ _a ∈ medium, (1 : Nat)) := by
      apply add_le_add
      · apply sum_le_sum
        intro a ha
        have h := hSmall a ha
        omega
      · exact sum_le_sum hMedium
    _ = 4 * small.card + medium.card := by simp [Nat.mul_comm]

end Erdos151.Order67
