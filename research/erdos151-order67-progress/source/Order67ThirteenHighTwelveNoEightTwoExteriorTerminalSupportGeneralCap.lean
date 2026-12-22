import Order67ThirteenHighTwelveNoEightNineATwoPTwoDExternalCaps

/-! A common finite support contradiction for the saturated exterior cases. -/
namespace Erdos151.Order67
open Finset

open Classical in
theorem two_exterior_terminal_support_general_cap
    {α : Type*} [DecidableEq α] (A Np Nr C : Finset α) (q s : α)
    (hSupport : C ⊆ insert q (insert s A))
    (hCombined : (C ∩ (A \ (Np ∪ Nr))).card + (C ∩ Np).card + (C ∩ Nr).card ≤ 3) : C.card ≤ 5 := by
  let R := A \ (Np ∪ Nr)
  have hPartition : C ∩ A ⊆ (C ∩ Np) ∪ (C ∩ Nr) ∪ (C ∩ R) := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxA := (mem_inter.mp hx).2
    by_cases hp : x ∈ Np
    . exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxC, hp⟩))))
    . by_cases hr : x ∈ Nr
      . exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hxC, hr⟩))))
      . exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hxC, mem_sdiff.mpr ⟨hxA, by simp [hp, hr]⟩⟩))
  have hAcap : (C ∩ A).card ≤ (C ∩ Np).card + (C ∩ Nr).card + (C ∩ R).card := by
    have hc := card_le_card hPartition
    have hu := card_union_le (C ∩ Np ∪ C ∩ Nr) (C ∩ R)
    have hv := card_union_le (C ∩ Np) (C ∩ Nr)
    omega
  have hOutside : (C \ A).card ≤ 2 := by
    have hSub : C \ A ⊆ {q,s} := by
      intro x hx
      have hx' := hSupport (mem_sdiff.mp hx).1
      simp only [mem_insert, mem_singleton] at hx' ⊢
      rcases hx' with he | he | he
      . exact Or.inl he
      . exact Or.inr he
      . exact False.elim ((mem_sdiff.mp hx).2 he)
    have hc := card_le_card hSub
    have ht : ({q,s} : Finset α).card ≤ 2 := by
      have hh := card_insert_le q ({s} : Finset α)
      simp only [card_singleton] at hh
      omega
    omega
  have hCards := card_sdiff_add_card_inter C A
  change (C ∩ R).card + (C ∩ Np).card + (C ∩ Nr).card ≤ 3 at hCombined
  omega

#print axioms two_exterior_terminal_support_general_cap
end Erdos151.Order67
