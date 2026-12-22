import Order67ThirteenHighTwelveSevenSpokeInactiveElevenSix

/-! Equality case for the seven-spoke selected-grade envelope. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem endpoint_cap_saturation
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (e : Endpoint G H I)
    (hEq : e.raw + e.markCount = 5 * e.J.card + 5 * e.width + e.deficit) :
    ∀ x ∈ e.J ∩ H,
      bareDegree G x + (if spokes G H x = 8 then 1 else 0) =
        10 + (7 - spokes G H x) := by
  let S := e.J ∩ H
  have hPoint : ∀ x ∈ S,
      bareDegree G x + (if spokes G H x = 8 then 1 else 0) ≤
        10 + (7 - spokes G H x) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hEnv := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
    by_cases h8 : spokes G H x = 8
    · simp [h8] at hEnv ⊢
      omega
    · have hCap := ctx.spokesCap x hxH
      have h7 : spokes G H x ≤ 7 := by omega
      simp [h8]
      omega
  have hMarks : (∑ x ∈ S, (if spokes G H x = 8 then 1 else 0)) = e.markCount := by
    have hSet : S.filter (fun x => spokes G H x = 8) = e.J ∩ e.marks := by
      ext x
      simp [S, Endpoint.marks, and_assoc, and_left_comm, and_comm]
    rw [← sum_filter, hSet]
    simp [Endpoint.markCount]
  have hCapSum : (∑ x ∈ S, (10 + (7 - spokes G H x))) = 10 * S.card + e.deficit := by
    rw [sum_add_distrib, sum_const, smul_eq_mul]
    simp [S, Endpoint.deficit, Nat.mul_comm]
  have hHighCap :
      (∑ x ∈ S, bareDegree G x) + e.markCount ≤ 10 * S.card + e.deficit := by
    have h := sum_le_sum (s := S) hPoint
    rw [sum_add_distrib, hMarks, hCapSum] at h
    exact h
  have hLowCap : (∑ x ∈ e.J \ H, bareDegree G x) ≤ 5 * (e.J \ H).card := by
    calc
      _ ≤ ∑ x ∈ e.J \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro x hx
        exact ctx.lowGrade x (mem_sdiff.mp hx).2
      _ = 5 * (e.J \ H).card := by simp [Nat.mul_comm]
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ e.J from inter_subset_left)
  change (∑ x ∈ e.J \ (e.J ∩ H), bareDegree G x) +
      (∑ x ∈ S, bareDegree G x) = e.raw at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hCard : (e.J \ H).card + S.card = e.J.card := by
    simpa [S] using card_sdiff_add_card_inter e.J H
  have hWidth : e.width = S.card := by simp [Endpoint.width, S]
  have hHighEq : (∑ x ∈ S, bareDegree G x) + e.markCount = 10 * S.card + e.deficit := by
    have hTot := hEq
    rw [← hSplit] at hTot
    rw [← hCard] at hTot
    rw [hWidth] at hTot
    have hLower : 10 * S.card + e.deficit ≤
        (∑ x ∈ S, bareDegree G x) + e.markCount := by
      omega
    exact le_antisymm hHighCap hLower
  intro x hx
  by_contra hne
  have hp := hPoint x hx
  have hStrict : bareDegree G x + (if spokes G H x = 8 then 1 else 0) <
      10 + (7 - spokes G H x) := by omega
  have hSumStrict := Finset.sum_lt_sum hPoint ⟨x, hx, hStrict⟩
  rw [sum_add_distrib, hMarks, hCapSum] at hSumStrict
  rw [hHighEq] at hSumStrict
  omega

/-- At equality, if every eight-spoke mark is selected, all selected highs
have zero low-spoke deficit. -/
theorem endpoint_exact_deficit_zero
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (e : Endpoint G H I)
    (hAllMarks : e.markCount = e.marks.card)
    (hExact : e.raw + e.markCount = 5 * e.J.card + 5 * e.width + e.deficit) :
    e.deficit = 0 := by
  have hDiff := card_sdiff_add_card_inter e.marks e.J
  rw [inter_comm] at hDiff
  change (e.marks \ e.J).card + e.markCount = e.marks.card at hDiff
  have hFull : e.marks ⊆ e.J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega
  have hSat := endpoint_cap_saturation ctx hH hAlpha hP e hExact
  have hSpokes : ∀ x ∈ e.J ∩ H, 7 ≤ spokes G H x := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hEq := hSat x hx
    by_contra hNot
    have hc6 : spokes G H x ≤ 6 := by omega
    have hNo8 : spokes G H x ≠ 8 := by omega
    have hbEq : bareDegree G x = 10 + (7 - spokes G H x) := by
      simpa [hNo8] using hEq
    by_cases hc6eq : spokes G H x = 6
    · have hb11 : bareDegree G x = 11 := by norm_num [hbEq, hc6eq]
      have hInactive : InactiveMark G H x := by
        intro y hy hxy
        have hyM : y ∈ e.marks := by
          simpa [Endpoint.marks] using hy
        have hyJ := hFull hyM
        exact e.independent (mem_inter.mp hx).1 hyJ
          (by intro hxy'; subst y; exact G.irrefl hxy.1) hxy.1
      exact (inactive_eleven_six_impossible ctx hH hAlpha hP hxH hb11 hc6eq hInactive).elim
    · by_cases hc5 : spokes G H x = 5
      · have hb12 : bareDegree G x = 12 := by norm_num [hbEq, hc5]
        have hFour := rank_twelve_no_p_degree_twelve_spokes_le_four
          ctx hH hAlpha hP hxH hb12
        omega
      · have hc4 : spokes G H x ≤ 4 := by omega
        have hb13 : 13 ≤ bareDegree G x := by rw [hbEq]; omega
        have hbAlpha : bareDegree G x ≤ G.indepNum := bare_degree_le_independence_number G x
        omega
  dsimp [Endpoint.deficit]
  apply Finset.sum_eq_zero
  intro x hx
  have hxH : x ∈ H := (mem_inter.mp hx).2
  have h7 := hSpokes x hx
  have h8 := ctx.spokesCap x hxH
  exact Nat.sub_eq_zero_of_le h7

/-- Pack the equality branch in the arithmetic seven-spoke profile. -/
theorem ten_seven_delta_zero_of_full_marks
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (e : Endpoint G H I) {η : ℕ}
    (hFull : e.markCount = e.marks.card) (hEta : η = 0)
    (hCap : e.raw + e.markCount + η = 5 * e.J.card + 5 * e.width + e.deficit) :
    e.deficit = 0 := by
  apply endpoint_exact_deficit_zero ctx hH hAlpha hP e hFull
  omega

#print axioms endpoint_cap_saturation
#print axioms endpoint_exact_deficit_zero
#print axioms ten_seven_delta_zero_of_full_marks
end Erdos151.Order67.SevenSpokes
