import Mathlib

/-! A grade-nine seven-spoke vertex occurs in the unique four-spoke hub's S. -/
namespace Erdos151.Order67
open Finset

theorem rank_eleven_zero_unique_four_exists_A_spoke
    {α : Type*} [DecidableEq α] (S : Finset α) (b c : α → ℕ)
    (hS : S.card = 7) (hSpoke : ∀ x ∈ S, c x ≤ 7)
    (hPoint : ∀ x ∈ S, b x ≤ 9 + (7 - c x))
    (hDelta : (∑ x ∈ S, (7 - c x)) ≤ 3)
    (hSum : 63 ≤ ∑ x ∈ S, b x) :
    ∃ x ∈ S, b x = 9 ∧ c x = 7 := by
  classical
  by_contra hNo
  let C := S.filter (fun x => c x = 7)
  let O := S \ C
  have hOcost : O.card ≤ 3 := by
    have hCardCost : O.card ≤ ∑ x ∈ O, (7 - c x) := by
      calc
        O.card = ∑ _x ∈ O, (1 : ℕ) := by simp
        _ ≤ ∑ x ∈ O, (7 - c x) := by
          apply sum_le_sum
          intro x hx
          have hxS := (mem_sdiff.mp hx).1
          have hxNot : c x ≠ 7 := by
            intro hc
            exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxS, hc⟩)
          have hc := hSpoke x hxS
          omega
    have hSubset : O ⊆ S := sdiff_subset
    have hSubsum : (∑ x ∈ O, (7 - c x)) ≤ ∑ x ∈ S, (7 - c x) := by
      apply sum_le_sum_of_subset_of_nonneg hSubset
      intro x hxO hxS
      exact Nat.zero_le _
    exact hCardCost.trans (hSubsum.trans hDelta)
  have hDisj : Disjoint C O := Finset.disjoint_left.mpr (by
    intro x hxC hxO
    exact (mem_sdiff.mp hxO).2 hxC)
  have hUnion : C ∪ O = S := by ext x; simp [C, O]; tauto
  have hCard : C.card + O.card = 7 := by
    calc
      _ = (C ∪ O).card := (card_union_of_disjoint hDisj).symm
      _ = S.card := congrArg Finset.card hUnion
      _ = 7 := hS
  have hNoC9 : ∀ x ∈ C, b x ≤ 8 := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hc := (mem_filter.mp hx).2
    have hbne : b x ≠ 9 := by
      intro hb
      exact hNo ⟨x, hxS, hb, hc⟩
    have hb := hPoint x hxS
    simp [hc] at hb
    omega
  have hCsum : (∑ x ∈ C, b x) ≤ 8 * C.card := by
    calc
      _ ≤ ∑ _x ∈ C, (8 : ℕ) := sum_le_sum fun x hx => hNoC9 x hx
      _ = _ := by simp [sum_const, smul_eq_mul, Nat.mul_comm]
  have hOsum : (∑ x ∈ O, b x) ≤ 9 * O.card + 3 := by
    have hUpper : (∑ x ∈ O, b x) ≤ ∑ x ∈ O, (9 + (7 - c x)) :=
      sum_le_sum fun x hx => hPoint x (mem_sdiff.mp hx).1
    have hEq : (∑ x ∈ O, (9 + (7 - c x))) =
        9 * O.card + ∑ x ∈ O, (7 - c x) := by
      calc
        _ = (∑ _x ∈ O, (9 : ℕ)) + (∑ x ∈ O, (7 - c x)) := by rw [sum_add_distrib]
        _ = _ := by simp [sum_const, smul_eq_mul, Nat.mul_comm]
    have hDeltaO : (∑ x ∈ O, (7 - c x)) ≤ 3 :=
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans hDelta
    omega
  have hSplitSum : (∑ x ∈ C, b x) + (∑ x ∈ O, b x) = ∑ x ∈ S, b x := by
    simpa [Nat.add_comm] using
      (sum_sdiff (f := b) (filter_subset (fun x => c x = 7) S))
  have hUpper : (∑ x ∈ S, b x) ≤ 62 := by
    calc
      _ = (∑ x ∈ C, b x) + (∑ x ∈ O, b x) := hSplitSum.symm
      _ ≤ 8 * C.card + (9 * O.card + 3) := add_le_add hCsum hOsum
      _ ≤ 62 := by omega
  omega

#print axioms rank_eleven_zero_unique_four_exists_A_spoke
end Erdos151.Order67
