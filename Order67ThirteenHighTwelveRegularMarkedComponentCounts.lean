import Order67ThirteenHighTwelveNoEightAllNineSevenAStarCycles
import Order67ThirteenHighTwelveRegularFourCycleCuts

/-! In three regular four-cycles containing five marks, four marks have a mate in their component. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem partition_inter_card_sum
    {V : Type*} [DecidableEq V] {P X : Finset V} {F : Finset (Finset V)}
    (hCover : F.biUnion id = P) (hSep : (F : Set (Finset V)).PairwiseDisjoint id) (hX : X ⊆ P) :
    (∑ C ∈ F, (C ∩ X).card) = X.card := by
  have he : F.biUnion (fun C => C ∩ X) = X := by
    ext x
    constructor
    · intro h
      obtain ⟨_, _, hx⟩ := mem_biUnion.mp h
      exact (mem_inter.mp hx).2
    · intro hx
      have hc : x ∈ F.biUnion id := hCover.symm ▸ hX hx
      obtain ⟨C, hC, hxC⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨C, hC, mem_inter.mpr ⟨hxC, hx⟩⟩
  have h := card_biUnion (show (F : Set (Finset V)).PairwiseDisjoint (fun C => C ∩ X) from
    fun C hC D hD hCD => (hSep hC hD hCD).mono inter_subset_left inter_subset_left)
  rw [he] at h
  exact h.symm

open Classical in
theorem three_components_five_marks_rich
    {V : Type*} [DecidableEq V] {P M : Finset V} {F : Finset (Finset V)}
    (hF3 : F.card = 3) (hCover : F.biUnion id = P) (hSep : (F : Set (Finset V)).PairwiseDisjoint id)
    (hMP : M ⊆ P) (hM5 : M.card = 5) (hC2 : ∀ C ∈ F, (C ∩ M).card ≤ 2) :
    let U := F.filter (fun C => (C ∩ M).card = 2)
    let D := U.biUnion (fun C => C ∩ M)
    (∀ C ∈ F, 1 ≤ (C ∩ M).card) ∧ D ⊆ M ∧ 4 ≤ D.card := by
  intro U D
  have hSum := partition_inter_card_sum hCover hSep hMP
  have hC1 (C : Finset V) (hC : C ∈ F) : 1 ≤ (C ∩ M).card := by
    have hRest := sum_le_sum (s := F.erase C) (f := fun X => (X ∩ M).card)
      (g := fun _ => (2 : ℕ)) (fun X hX => hC2 X (mem_of_mem_erase hX))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hC, hF3] at hRest
    have h := sum_erase_add F (fun X => (X ∩ M).card) hC
    omega
  have hDS : D ⊆ M := fun v hv => by
    obtain ⟨_, _, hm⟩ := mem_biUnion.mp hv
    exact (mem_inter.mp hm).2
  have hDsum := card_biUnion (show (U : Set (Finset V)).PairwiseDisjoint (fun C => C ∩ M) from
    fun C hC D hD hCD => (hSep (mem_filter.mp hC).1 (mem_filter.mp hD).1 hCD).mono inter_subset_left inter_subset_left)
  change D.card = _ at hDsum
  have hDU : D.card = 2 * U.card := by
    rw [hDsum, show (∑ C ∈ U, (C ∩ M).card) = ∑ _C ∈ U, (2 : ℕ) from sum_congr rfl (fun C hC => (mem_filter.mp hC).2)]
    simp [Nat.mul_comm]
  have hUp := sum_le_sum (s := F) (f := fun C => (C ∩ M).card)
    (g := fun C => 1 + if (C ∩ M).card = 2 then (1 : ℕ) else 0) (fun C hC => by
      have h := hC2 C hC
      split <;> omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, hF3, ← sum_filter, sum_const, smul_eq_mul] at hUp
  change (∑ C ∈ F, (C ∩ M).card) ≤ 3 * 1 + U.card * 1 at hUp
  exact ⟨hC1, hDS, by omega⟩

#print axioms partition_inter_card_sum
#print axioms three_components_five_marks_rich
end Erdos151.Order67.RankTwelveCrossing
