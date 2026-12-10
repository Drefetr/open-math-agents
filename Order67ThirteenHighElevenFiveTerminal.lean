import Order67ThirteenHighElevenLowIndependence

/-! Equality profile of the five-eight-spoke terminal at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_five_eights_terminal_equality
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card = 5) (hRet : 6 ≤ bareContacts G (I \ H) u)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    (I ∩ U).card = 3 ∧ (∑ v ∈ I ∩ H, (7 - spokes G H v)) = 3 ∧
      effective G I = 74 ∧ (∑ v ∈ I, bareDegree G v) = 78 ∧ bareContacts G I u = 6 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let k := (I ∩ U).card
  let δ := ∑ v ∈ S, (7 - spokes G H v)
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hI huH huI hFloor
  simp only [hu8, if_pos] at hMark
  change 74 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤ 5 * I.card + 26 + 1 + 2 * k at hMark
  have hSelected : S.filter (fun x => x ∈ U) = I ∩ U := by
    ext x
    simp only [S, U, mem_filter, mem_inter]
    tauto
  have hHigh1 : (∑ v ∈ S, bareDegree G v) ≤ 9 * S.card + δ := by
    have hEach : ∀ v ∈ S, bareDegree G v ≤ 9 + (7 - spokes G H v) := by
      intro v hv
      have hvH := (mem_inter.mp hv).2
      by_cases hv8 : spokes G H v = 8
      · have hc := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha hvH hv8
        have hCut := (bare_row_cut (G := G) (H := H) v).1
        have hCut2 := (bare_row_cut (G := G) (H := H) v).2
        change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
        change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
        omega
      · have hc := rank_eleven_non_eight_grade_spoke_le_sixteen c hH hAlpha hvH hv8
        have hs := c.spokesCap v hvH
        omega
    have h := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    change _ ≤ S.card * 9 + δ at h
    omega
  have hHigh2 : (∑ v ∈ S, bareDegree G v) + 2 * k ≤ 11 * S.card := by
    have hEach : ∀ v ∈ S, bareDegree G v + (if v ∈ U then 2 else 0) ≤ 11 := by
      intro v hv
      have hb := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
      by_cases hvU : v ∈ U
      · obtain ⟨hvH, hv8⟩ := mem_filter.mp hvU
        have hc := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha hvH hv8
        have hCut := (bare_row_cut (G := G) (H := H) v).1
        have hCut2 := (bare_row_cut (G := G) (H := H) v).2
        change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
        change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
        simp only [if_pos hvU]
        omega
      · simp only [if_neg hvU]
        omega
    have h := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, hSelected, sum_const, smul_eq_mul] at h
    change _ + k * 2 ≤ _ at h
    omega
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 4 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  change S.card = 5 at hWidth
  have hCenterEx := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  change U.card = 5 at hMany
  change k = 3 ∧ δ = 3 ∧ effective G I = 74 ∧ (∑ v ∈ I, bareDegree G v) = 78 ∧ bareContacts G I u = 6
  omega

open Classical in
/-- The two non-eight-spoke highs in a five-hub terminal have profiles
(11,5) and (10,6), in one order or the other. -/
theorem rank_eleven_five_eights_terminal_exterior_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card = 5) (hRet : 6 ≤ bareContacts G (I \ H) u)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ x y : Fin 67, (I ∩ H) \ U = {x, y} ∧ x ≠ y ∧
      ((bareDegree G x = 11 ∧ spokes G H x = 5 ∧ bareDegree G y = 10 ∧ spokes G H y = 6) ∨
       (bareDegree G x = 10 ∧ spokes G H x = 6 ∧ bareDegree G y = 11 ∧ spokes G H y = 5)) := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let T := I ∩ U
  let X := S \ U
  have hEq := rank_eleven_five_eights_terminal_equality c hH hAlpha huH hu8 hI hI11 hWidth hRet hMany
  have hT3 : T.card = 3 := hEq.1
  have hDelta : (∑ v ∈ S, (7 - spokes G H v)) = 3 := hEq.2.1
  have hRaw : (∑ v ∈ I, bareDegree G v) = 78 := hEq.2.2.2.1
  have hST : S ∩ U = T := by
    ext v
    simp only [S, T, U, mem_filter, mem_inter]
    tauto
  have hPart := card_sdiff_add_card_inter S U
  rw [hST, hWidth, hT3] at hPart
  have hX2 : X.card = 2 := by change (S \ U).card = 2; omega
  obtain ⟨x, y, hxy, hXY⟩ := card_eq_two.mp hX2
  have hxX : x ∈ X := by rw [hXY]; simp
  have hyX : y ∈ X := by rw [hXY]; simp
  have hxH : x ∈ H := (mem_inter.mp (mem_sdiff.mp hxX).1).2
  have hyH : y ∈ H := (mem_inter.mp (mem_sdiff.mp hyX).1).2
  have hxB : bareDegree G x ≤ 11 := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
  have hyB : bareDegree G y ≤ 11 := (bare_degree_le_independence_number G y).trans (le_of_eq hAlpha)
  have hTsub : T ⊆ S := by
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).1⟩
  have hTGrade (v : Fin 67) (hv : v ∈ T) : bareDegree G v ≤ 9 := by
    have hvU := (mem_inter.mp hv).2
    have hContact := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha (mem_filter.mp hvU).1 (mem_filter.mp hvU).2
    have hCut := (bare_row_cut (G := G) (H := H) v).1
    have hCut2 := (bare_row_cut (G := G) (H := H) v).2
    change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
    change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
    have hv8 := (mem_filter.mp hvU).2
    omega
  have hTsum := sum_le_sum hTGrade
  rw [sum_const, smul_eq_mul, hT3] at hTsum
  have hSplit := sum_sdiff (f := fun v => bareDegree G v) hTsub
  have hSdiff : S \ T = X := by
    ext v
    simp only [S, T, X, U, mem_sdiff, mem_inter, mem_filter]
    tauto
  rw [hSdiff, hXY, sum_pair hxy] at hSplit
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  rw [hI11, hWidth] at hCards
  have hRawSplit := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hRawSplit
  have hPair : 21 ≤ bareDegree G x + bareDegree G y := by omega
  have hx10 : 10 ≤ bareDegree G x := by omega
  have hy10 : 10 ≤ bareDegree G y := by omega
  have hDefX : (∑ v ∈ X, (7 - spokes G H v)) ≤ 3 := by
    have h := sum_le_sum_of_subset_of_nonneg (s := X) (t := S)
      (f := fun v => 7 - spokes G H v) sdiff_subset (fun _ _ _ => Nat.zero_le _)
    omega
  rw [hXY, sum_pair hxy] at hDefX
  have hCaseX : bareDegree G x = 10 ∨ bareDegree G x = 11 := by omega
  have hCaseY : bareDegree G y = 10 ∨ bareDegree G y = 11 := by omega
  rcases hCaseX with hx10e | hx11 <;> rcases hCaseY with hy10e | hy11
  · omega
  · have hxC := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH hx10e
    have hyC := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hyH hy11
    exact ⟨x, y, hXY, hxy, Or.inr ⟨hx10e, by omega, hy11, by omega⟩⟩
  · have hxC := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hxH hx11
    have hyC := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hyH hy10e
    exact ⟨x, y, hXY, hxy, Or.inl ⟨hx11, by omega, hy10e, by omega⟩⟩
  · have hxC := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hxH hx11
    have hyC := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hyH hy11
    omega

#print axioms rank_eleven_five_eights_terminal_exterior_profile
#print axioms rank_eleven_five_eights_terminal_equality
end Erdos151.Order67