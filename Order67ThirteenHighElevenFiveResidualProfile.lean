import Order67ThirteenHighElevenFiveResidualGradeCap

/-! The residual non-isolate highs lie strictly below the isolate grade. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_five_eights_nonisolated_grade_spoke_sum_le_fifteen
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H)
    (hpNotU : p ∉ H.filter fun y => spokes G H y = 8) :
    spokes G H p ≤ 7 ∧ bareDegree G p + spokes G H p ≤ 15 := by
  obtain ⟨hb, hGradeNine⟩ := rank_eleven_five_eights_nonisolated_grade_cap
    c hH hAlpha hMany hpH hpNotU
  have hc := c.spokesCap p hpH
  have hc7 : spokes G H p ≤ 7 := by
    by_contra! hc8
    have heq : spokes G H p = 8 := by omega
    exact hpNotU (mem_filter.mpr ⟨hpH, heq⟩)
  constructor
  · exact hc7
  · by_cases hc6 : spokes G H p ≤ 6
    · omega
    · have hcEq : spokes G H p = 7 := by omega
      have hb8 : bareDegree G p ≤ 8 := by
        by_contra! hb9
        have hbEq : bareDegree G p = 9 := by omega
        have hcLe := hGradeNine hbEq
        omega
      omega

#print axioms rank_eleven_five_eights_nonisolated_grade_spoke_sum_le_fifteen

open Classical in
theorem rank_eleven_five_eights_total_grade_spoke_sum_le_two_hundred
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5) :
    (∑ x ∈ H, (bareDegree G x + spokes G H x)) ≤ 200 := by
  let U := H.filter fun y => spokes G H y = 8
  let f := fun x : Fin 67 => bareDegree G x + spokes G H x
  have hUsub : U ⊆ H := filter_subset _ _
  have hUcard : U.card = 5 := by simpa [U] using hMany
  have hOuterCard : (H \ U).card = 8 := by
    have hCard := card_sdiff_add_card_inter H U
    have hInter : H ∩ U = U := inter_eq_right.mpr hUsub
    rw [hInter, hH, hUcard] at hCard
    omega
  have hUeach : ∀ x ∈ U, f x = 16 := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hx8 := (mem_filter.mp hx).2
    have hb := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hxH hx8
    simp [f, hb, hx8]
  have hUsum : (∑ x ∈ U, f x) = 80 := by
    calc
      _ = ∑ x ∈ U, (16 : ℕ) := by apply sum_congr rfl; intro x hx; exact hUeach x hx
      _ = 80 := by simp [hUcard]
  have hOuterEach : ∀ x ∈ H \ U, f x ≤ 15 := by
    intro x hx
    have hxH := (mem_sdiff.mp hx).1
    have hxNotU := (mem_sdiff.mp hx).2
    have hcap := rank_eleven_five_eights_nonisolated_grade_spoke_sum_le_fifteen
      c hH hAlpha hMany hxH hxNotU
    exact hcap.2
  have hOutsum : (∑ x ∈ H \ U, f x) ≤ 120 := by
    calc
      _ ≤ ∑ x ∈ H \ U, (15 : ℕ) := sum_le_sum hOuterEach
      _ = 120 := by simp [hOuterCard]
  have hSplit : (∑ x ∈ H \ U, f x) + ∑ x ∈ H ∩ U, f x = ∑ x ∈ H, f x :=
    sum_sdiff (f := f) hUsub
  have hTotal : (∑ x ∈ H, f x) ≤ 200 := by
    rw [← hSplit, inter_eq_right.mpr hUsub, hUsum]
    omega
  simpa [f] using hTotal

#print axioms rank_eleven_five_eights_total_grade_spoke_sum_le_two_hundred

end Erdos151.Order67
