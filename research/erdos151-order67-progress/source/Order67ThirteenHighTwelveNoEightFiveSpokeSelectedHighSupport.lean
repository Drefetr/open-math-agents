import Order67ThirteenHighTwelveNoEightFiveSpokeATerminalZeroShortage

/-! A selected five-spoke high excludes all other deficient highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem five_spoke_selected_high_support
    {G : SimpleGraph (Fin 67)} {H J A : Finset (Fin 67)} {x : Fin 67}
    (hAsub : A ⊆ H) (hxA : x ∉ A) (hxH : x ∈ H) (hxJ : x ∈ J)
    (hx5 : spokes G H x ≤ 5) (hWidth : (J ∩ H).card = 6)
    (hDelta : (∑ z ∈ J ∩ H, (7 - spokes G H z)) ≤ 2)
    (hClass : ∀ z ∈ H, z ≠ x → z ∉ A → spokes G H z ≤ 6) :
    (J ∩ H) \ {x} ⊆ A ∧ (J ∩ A).card = 5 := by
  have hSupport : (J ∩ H) \ {x} ⊆ A := by
    intro z hz
    have hzJ := (mem_inter.mp (mem_sdiff.mp hz).1).1
    have hzH := (mem_inter.mp (mem_sdiff.mp hz).1).2
    have hzx : z ≠ x := by
      intro he
      exact (mem_sdiff.mp hz).2 (mem_singleton.mpr he)
    by_contra hzA
    have hz6 := hClass z hzH hzx hzA
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({x,z} : Finset (Fin 67))) (t := J ∩ H)
      (f := fun y => 7 - spokes G H y)
      (by intro y hy; simp only [mem_insert, mem_singleton] at hy; rcases hy with rfl | rfl
          . exact mem_inter.mpr ⟨hxJ, hxH⟩
          . exact mem_inter.mpr ⟨hzJ, hzH⟩)
      (by intros; omega)
    simp [Ne.symm hzx] at hPair
    omega
  have hxT : x ∈ J ∩ H := mem_inter.mpr ⟨hxJ, hxH⟩
  have hEq : J ∩ A = (J ∩ H) \ {x} := by
    ext z
    constructor
    . intro hz
      have hzA := (mem_inter.mp hz).2
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hz).1, hAsub hzA⟩,
        by intro he; have hzx := mem_singleton.mp he; subst z; exact hxA hzA⟩
    . intro hz
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp hz).1).1, hSupport hz⟩
  refine ⟨hSupport, ?_⟩
  rw [hEq, sdiff_singleton_eq_erase, card_erase_of_mem hxT, hWidth]

#print axioms five_spoke_selected_high_support
end Erdos151.Order67
