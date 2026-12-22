import Order67ThirteenHighTwelveElevenTwoNearTenExternal

/-! External-triple grade sum at seven deficit units. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
/-- An independent external triple of total deficit at most seven and grades at
most ten has total bare grade at most 28. -/
theorem rank_twelve_eleven_two_independent_external_triple_grade_sum_le_thirty_one
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hWind : G.IsIndepSet ((H \ bareRow G u).erase u))
    (hDelta : (∑ x ∈ (H \ bareRow G u).erase u, (7 - spokes G H x)) ≤ 7) :
    (∑ x ∈ (H \ bareRow G u).erase u, bareDegree G x) ≤ 31 := by
  let B := bareRow G u
  let W := (H \ B).erase u
  let D := W.filter (fun x => bareDegree G x = 10)
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hBWidth : (B ∩ H).card = 9 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 4 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hBWidth, hH] at hc
    omega
  have hW3 : W.card = 3 := by
    change ((H \ B).erase u).card = 3
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hEach : ∀ q ∈ D, 5 ≤ 7 - spokes G H q := by
    intro q hqD
    have hqW := (mem_filter.mp hqD).1
    have hq10 := (mem_filter.mp hqD).2
    have hqH := (mem_sdiff.mp (mem_of_mem_erase hqW)).1
    have hqB := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
    have hqu : q ≠ u := ne_of_mem_erase hqW
    have hqCap := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hqH hq10
    have hSelected : bareRow G q ∩ H ⊆ B := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      have hqx := (mem_filter.mp hxC).2
      by_contra hxB
      by_cases hxu : x = u
      · subst x
        exact hqB (mem_filter.mpr ⟨mem_univ _, ⟨hqx.1.symm, fun ⟨z, huz, hqz⟩ => hqx.2 ⟨z, hqz, huz⟩⟩⟩)
      · have hxW : x ∈ W := mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hxB⟩⟩
        exact hWind hqW hxW hqx.1.ne hqx.1
    by_contra! hn
    have hqLow : 3 ≤ spokes G H q := by omega
    by_cases hq6 : spokes G H q = 6
    · exact rank_twelve_eleven_two_no_ten_six_high c hH hAlpha hSpokes huH hu11 hu2 hqH hq10 hq6
    · exact rank_twelve_eleven_two_external_ten_mid_spokes_requires_external_neighbor c hH hAlpha hSpokes
        huH hu11 hu2 hqH hqu hqB hq10 hqLow (by omega) hSelected
  let F := W.filter (fun x => bareDegree G x = 11)
  have hDefEach : ∀ x ∈ W,
      (if bareDegree G x = 10 then 5 else 0) + (if bareDegree G x = 11 then 3 else 0) ≤ 7 - spokes G H x := by
    intro x hx
    by_cases hx10 : bareDegree G x = 10
    · have hd := hEach x (mem_filter.mpr ⟨hx, hx10⟩)
      simp [hx10] at *
      omega
    · by_cases hx11 : bareDegree G x = 11
      · have hxH := (mem_sdiff.mp (mem_of_mem_erase hx)).1
        have hs4 := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hxH hx11
        simp [hx10, hx11] at *
        omega
      · simp [hx10, hx11]
  have hDefSum := sum_le_sum hDefEach
  rw [sum_add_distrib, ← sum_filter, ← sum_filter] at hDefSum
  simp only [sum_const, smul_eq_mul] at hDefSum
  change D.card * 5 + F.card * 3 ≤ ∑ x ∈ W, (7 - spokes G H x) at hDefSum
  change (∑ x ∈ W, (7 - spokes G H x)) ≤ 7 at hDelta
  have hEachGrade : ∀ x ∈ W, bareDegree G x ≤
      9 + (if bareDegree G x = 10 then 1 else 0) + (if bareDegree G x = 11 then 2 else 0) := by
    intro x hx
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hx)).1
    have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hxH
    by_cases hx10 : bareDegree G x = 10
    · simp [hx10]
    · by_cases hx11 : bareDegree G x = 11
      · simp [hx10, hx11]
      · simp only [hx10, hx11, ite_false, add_zero]
        omega
  have hGrades := sum_le_sum hEachGrade
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, ← sum_filter] at hGrades
  simp only [sum_const, smul_eq_mul, mul_one] at hGrades
  change (∑ x ∈ W, bareDegree G x) ≤ W.card * 9 + D.card + F.card * 2 at hGrades
  change (∑ x ∈ W, bareDegree G x) ≤ 31
  omega

#print axioms rank_twelve_eleven_two_independent_external_triple_grade_sum_le_thirty_one
end Erdos151.Order67