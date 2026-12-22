import Order67ThirteenHighTwelveNoEightFiveSpokeSelectedHighSupport

/-! Saturated R/D high support has at most five selected highs. -/
namespace Erdos151.Order67
open Finset

open Classical in
theorem r_d_terminal_support_at_most_five
    {α : Type*} [DecidableEq α] (A Np Nr Nq Ns C : Finset α) (q : α)
    (hPartition : A ⊆ (Np ∪ Nr) ∪ (Nq ∪ Ns))
    (hSupport : C ⊆ insert q A)
    (hQzero : (C ∩ Nq).card = 0) (hS : (C ∩ Ns).card ≤ 1)
    (hP : (C ∩ Np).card + (C ∩ Nr).card ≤ 3) : C.card ≤ 5 := by
  have hSub : C ∩ A ⊆ ((C ∩ Np) ∪ (C ∩ Nr)) ∪ ((C ∩ Nq) ∪ (C ∩ Ns)) := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    have hxA := (mem_inter.mp hx).2
    rcases mem_union.mp (hPartition hxA) with hP | hQ
    . rcases mem_union.mp hP with hp | hr
      . exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxC,hp⟩))))
      . exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hxC,hr⟩))))
    . rcases mem_union.mp hQ with hq | hs
      . exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxC,hq⟩))))
      . exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hxC,hs⟩))))
  have hCap : (C ∩ A).card ≤ 4 := by
    have hc := card_le_card hSub
    have h1 := card_union_le ((C ∩ Np) ∪ (C ∩ Nr)) ((C ∩ Nq) ∪ (C ∩ Ns))
    have h2 := card_union_le (C ∩ Np) (C ∩ Nr)
    have h3 := card_union_le (C ∩ Nq) (C ∩ Ns)
    omega
  have hOutside : (C \ A).card ≤ 1 := by
    have hSub' : C \ A ⊆ {q} := by
      intro x hx
      rcases mem_insert.mp (hSupport (mem_sdiff.mp hx).1) with he | hxA
      . exact mem_singleton.mpr he
      . exact False.elim ((mem_sdiff.mp hx).2 hxA)
    have hc := card_le_card hSub'
    simpa using hc
  have hCards := card_sdiff_add_card_inter C A
  omega

#print axioms r_d_terminal_support_at_most_five
end Erdos151.Order67
