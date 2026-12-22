import Order67ThirteenHighTwelveNoEightElevenATerminalDeficitBudget

/-! At eleven A, only the other external high can consume a high neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ManyHigh (bareRow)

open Classical in
theorem eleven_a_external_high_neighbor_count
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)} {x y : Fin 67}
    (hH : H.card = 13) (hA : A.card = 11) (hAsub : A ⊆ H)
    (hxH : x ∈ H) (hyH : y ∈ H) (hxy : x ≠ y)
    (hxA : x ∉ A) (hyA : y ∉ A) :
    (bareRow G x ∩ H).card ≤ (A.filter (Bare G x)).card + 1 ∧
      (¬ Bare G x y → (bareRow G x ∩ H).card ≤ (A.filter (Bare G x)).card) := by
  let N := A.filter (Bare G x)
  have hOut2 : (H \ A).card = 2 := by rw [card_sdiff_of_subset hAsub, hH, hA]
  have hPairSub : ({x,y} : Finset (Fin 67)) ⊆ H \ A := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    . exact mem_sdiff.mpr ⟨hxH, hxA⟩
    . exact mem_sdiff.mpr ⟨hyH, hyA⟩
  have hPair2 : ({x,y} : Finset (Fin 67)).card = 2 := by simp [hxy]
  have hOut : H \ A = {x,y} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hSub : bareRow G x ∩ H ⊆ insert y N := by
    intro z hz
    have hxz := (mem_filter.mp (mem_inter.mp hz).1).2
    have hzH := (mem_inter.mp hz).2
    by_cases hzA : z ∈ A
    . exact mem_insert_of_mem (mem_filter.mpr ⟨hzA, hxz⟩)
    . have hzOut : z ∈ H \ A := mem_sdiff.mpr ⟨hzH, hzA⟩
      rw [hOut] at hzOut
      simp only [mem_insert, mem_singleton] at hzOut
      rcases hzOut with hzx | hzy
      . exact False.elim (hxz.1.ne hzx.symm)
      . exact mem_insert.mpr (Or.inl hzy)
  constructor
  . have hc := card_le_card hSub
    have hi := card_insert_le y N
    change (bareRow G x ∩ H).card ≤ N.card + 1
    omega
  . intro hNot
    have hSub' : bareRow G x ∩ H ⊆ N := by
      intro z hz
      have hxz := (mem_filter.mp (mem_inter.mp hz).1).2
      rcases mem_insert.mp (hSub hz) with hzy | hzN
      . subst z; exact False.elim (hNot hxz)
      . exact hzN
    exact card_le_card hSub'

#print axioms eleven_a_external_high_neighbor_count
end Erdos151.Order67
