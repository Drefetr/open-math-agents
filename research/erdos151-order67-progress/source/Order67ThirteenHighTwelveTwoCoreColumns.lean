import Order67ThirteenHighTwelveIndexedCutCoreContacts

import Order67ThirteenHighTwelveCutRowTriangleFree

import Order67ThirteenHighTwelveRowMultiplicityCard

/-! The two omitted-column contacts are sums of the corresponding row counts. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open scoped Classical
open MaximumCutTerra (rowMultiplicity rowMultiplicity_eq_card_filter)

theorem two_core_column_contacts (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (hb : ∀ j, m j < 4) :
    contacts (indexedCut (by decide : 2+11=13) B m)
        ((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13)))
        (outsideCutLabel (by decide : 2+11=13) 0) = rowMultiplicity m 1 + rowMultiplicity m 3 ∧
    contacts (indexedCut (by decide : 2+11=13) B m)
        ((univ : Finset (Fin 11)).image (insideLabel (by decide : 2+11=13)))
        (outsideCutLabel (by decide : 2+11=13) 1) = rowMultiplicity m 2 + rowMultiplicity m 3 := by
  have hset0 : ((univ : Finset (Fin 11)).filter fun j => (m j).testBit (0 : Fin 2) = true) =
      ((univ : Finset (Fin 11)).filter fun j => m j = 1) ∪
      ((univ : Finset (Fin 11)).filter fun j => m j = 3) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_union]
    have hc : m j = 0 ∨ m j = 1 ∨ m j = 2 ∨ m j = 3 := by have := hb j; omega
    rcases hc with h | h | h | h <;> simp [h] <;> decide
  have hset1 : ((univ : Finset (Fin 11)).filter fun j => (m j).testBit (1 : Fin 2) = true) =
      ((univ : Finset (Fin 11)).filter fun j => m j = 2) ∪
      ((univ : Finset (Fin 11)).filter fun j => m j = 3) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_union]
    have hc : m j = 0 ∨ m j = 1 ∨ m j = 2 ∨ m j = 3 := by have := hb j; omega
    rcases hc with h | h | h | h <;> simp [h] <;> decide
  have hdis13 : Disjoint ((univ : Finset (Fin 11)).filter fun j => m j = 1)
      ((univ : Finset (Fin 11)).filter fun j => m j = 3) := by
    apply Finset.disjoint_left.mpr
    intro j h1 h3
    have ha := (mem_filter.mp h1).2
    have hb := (mem_filter.mp h3).2
    omega
  have hdis23 : Disjoint ((univ : Finset (Fin 11)).filter fun j => m j = 2)
      ((univ : Finset (Fin 11)).filter fun j => m j = 3) := by
    apply Finset.disjoint_left.mpr
    intro j h2 h3
    have ha := (mem_filter.mp h2).2
    have hb := (mem_filter.mp h3).2
    omega
  constructor
  · rw [indexed_cut_core_selected_contacts,hset0,card_union_of_disjoint hdis13,
      ← rowMultiplicity_eq_card_filter,← rowMultiplicity_eq_card_filter]
  · rw [indexed_cut_core_selected_contacts,hset1,card_union_of_disjoint hdis23,
      ← rowMultiplicity_eq_card_filter,← rowMultiplicity_eq_card_filter]


theorem two_core_edge_forces_no_special (B : SimpleGraph (Fin 2)) (m : Fin 11 → Nat)
    (hTri : AtlasTriangleFree (indexedCut (by decide : 2+11=13) B m))
    (hEdge : B.Adj 0 1) : rowMultiplicity m 3 = 0 := by
  apply List.count_eq_zero.mpr
  intro hmem
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hmem
  have hh := indexed_cut_row_mask_independent (by decide : 2+11=13) B m hTri j 0 1 hEdge
  apply hh
  rw [hj]
  decide

#print axioms two_core_edge_forces_no_special

theorem indexed_cut_omitted_labels {r w : Nat} (hw : r+w=13) :
    (univ : Finset (Fin 13)) \ ((univ : Finset (Fin w)).image (insideLabel hw)) =
      (univ : Finset (Fin r)).image (outsideCutLabel hw) := by
  ext z
  obtain ⟨u,rfl⟩ := (cutIndex hw).surjective z
  cases u with
  | inl i =>
    simp only [mem_sdiff,mem_univ,true_and,mem_image]
    constructor
    · intro _
      exact ⟨i,rfl⟩
    · intro _
      rintro ⟨j,heq⟩
      have hh : (Sum.inr j : Fin r ⊕ Fin w) = Sum.inl i := (cutIndex hw).injective heq
      cases hh
  | inr j =>
    simp only [mem_sdiff,mem_univ,true_and,mem_image]
    constructor
    · intro hh
      exact False.elim (hh ⟨j,rfl⟩)
    · rintro ⟨i,heq⟩
      have hh : (Sum.inl i : Fin r ⊕ Fin w) = Sum.inr j := (cutIndex hw).injective heq
      cases hh

theorem indexed_cut_omitted_sum {r w : Nat} (hw : r+w=13) (f : Fin 13 → Nat) :
    (∑ i ∈ (univ : Finset (Fin 13)) \ ((univ : Finset (Fin w)).image (insideLabel hw)), f i) =
      ∑ i : Fin r, f (outsideCutLabel hw i) := by
  rw [indexed_cut_omitted_labels]
  rw [sum_image]
  intro i _ j _ heq
  apply Sum.inl.inj
  exact (cutIndex hw).injective heq


#print axioms indexed_cut_omitted_labels
#print axioms indexed_cut_omitted_sum
#print axioms two_core_column_contacts
end Erdos151.Order67.RankTwelveSupport
