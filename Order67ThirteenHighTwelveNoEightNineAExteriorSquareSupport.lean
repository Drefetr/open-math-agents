import Order67ThirteenHighTwelveNoEightATerminalPureNoExcess

/-! Finite support obstruction used in the nine-A exterior square. -/
namespace Erdos151.Order67
open Finset

open Classical in
theorem nine_a_exterior_square_support_impossible
    {α : Type*} [DecidableEq α] (A Np Nr C : Finset α) (a q s : α)
    (hNine : A.card = 9) (hNp : Np ⊆ A) (hNr : Nr ⊆ A)
    (hNp3 : Np.card = 3) (hNr3 : Nr.card = 3) (hDisj : Disjoint Np Nr)
    (haA : a ∈ A) (haNp : a ∉ Np) (haNr : a ∉ Nr) (haC : a ∉ C)
    (hSupport : C ⊆ insert q (insert s A)) (hSix : C.card = 6)
    (hAtMost : (C ∩ Np).card ≤ 1 ∧ (C ∩ Nr).card ≤ 1)
    (hBoth : s ∈ C → (C ∩ Np).card = 0 ∧ (C ∩ Nr).card = 0) : False := by
  let B := A \ (Np ∪ Nr)
  have hUnionSub : Np ∪ Nr ⊆ A := union_subset hNp hNr
  have hB3 : B.card = 3 := by
    change (A \ (Np ∪ Nr)).card = 3
    rw [card_sdiff_of_subset hUnionSub, card_union_of_disjoint hDisj, hNine, hNp3, hNr3]
  have haB : a ∈ B := mem_sdiff.mpr ⟨haA, fun ha => by
    rcases mem_union.mp ha with h | h
    . exact haNp h
    . exact haNr h⟩
  have hBcard : (C ∩ B).card ≤ 2 := by
    have hSub : C ∩ B ⊆ B.erase a := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => haC (he ▸ (mem_inter.mp hx).1), (mem_inter.mp hx).2⟩
    have hc := card_le_card hSub
    rw [card_erase_of_mem haB, hB3] at hc
    omega
  have hPartition : C ∩ A ⊆ (C ∩ Np) ∪ (C ∩ Nr) ∪ (C ∩ B) := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxA := (mem_inter.mp hx).2
    by_cases hp : x ∈ Np
    . exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxC, hp⟩))))
    . by_cases hr : x ∈ Nr
      . exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hxC, hr⟩))))
      . exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hxC, mem_sdiff.mpr ⟨hxA, by simp [hp, hr]⟩⟩))
  have hAcap : (C ∩ A).card ≤ (C ∩ Np).card + (C ∩ Nr).card + (C ∩ B).card := by
    have hc := card_le_card hPartition
    have hu := card_union_le (C ∩ Np ∪ C ∩ Nr) (C ∩ B)
    have hv := card_union_le (C ∩ Np) (C ∩ Nr)
    omega
  have hCA := card_sdiff_add_card_inter C A
  by_cases hs : s ∈ C
  . have hc : (C \ A).card ≤ 2 := by
      have hSub : C \ A ⊆ {q,s} := by
        intro x hx
        have hx' := hSupport (mem_sdiff.mp hx).1
        simp only [mem_insert, mem_singleton] at hx' ⊢
        rcases hx' with he | he | he
        . exact Or.inl he
        . exact Or.inr he
        . exact False.elim ((mem_sdiff.mp hx).2 he)
      have hb := card_le_card hSub
      have ht : ({q,s} : Finset α).card ≤ 2 := by
        have hh := card_insert_le q ({s} : Finset α)
        simp only [card_singleton] at hh
        omega
      omega
    have hb := hBoth hs
    omega
  . have hc : (C \ A).card ≤ 1 := by
      have hSub : C \ A ⊆ {q} := by
        intro x hx
        have hx' := hSupport (mem_sdiff.mp hx).1
        simp only [mem_insert, mem_singleton] at hx'
        rcases hx' with he | he | he
        . exact mem_singleton.mpr he
        . exact False.elim (hs (he ▸ (mem_sdiff.mp hx).1))
        . exact False.elim ((mem_sdiff.mp hx).2 he)
      have hb := card_le_card hSub
      simpa using hb
    omega

#print axioms nine_a_exterior_square_support_impossible
end Erdos151.Order67
