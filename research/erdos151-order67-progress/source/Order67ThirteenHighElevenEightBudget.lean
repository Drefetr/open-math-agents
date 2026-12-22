import Order67ThirteenHighElevenInitialGrades

/-! Refined eight-spoke packing budget at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

open Classical in
/-- Every eight-spoke high has at most one high bare contact at rank eleven. -/
theorem rank_eleven_eight_spoke_high_contacts_le_one
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) : bareContacts G H u ≤ 1 := by
  have hGrade : bareDegree G u ≤ 9 := by
    have hb := (bare_degree_le_independence_number G u).trans (le_of_eq hAlpha)
    by_cases h11 : bareDegree G u = 11
    · have h := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha huH h11
      omega
    · by_cases h10 : bareDegree G u = 10
      · have h := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha huH h10
        omega
      · omega
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  have hCut2 := (bare_row_cut (G := G) (H := H) u).2
  change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
  change (bareRow G u ∩ H).card = bareContacts G H u at hCut2
  omega
open Classical in
/-- For any independent set and any valid effective floor, an omitted
 eight-spoke high incurs its retained spokes and every other omitted U high
 incurs at least one shortage. -/
theorem rank_eleven_marked_budget_with_shortages
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hI : G.IsIndepSet I)
    (huH : u ∈ H) (huI : u ∉ I)
    (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    floor + U.card + bareContacts G (I \ H) u + δ + bareRemainingExcess G H I u +
      (∑ y ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let O := (U \ I).erase u
  let Y := (H \ I).erase u
  let d (x : Fin 67) := 7 - spokes G H x
  let D (x : Fin 67) := 8 - spokes G H x
  let q (y : Fin 67) := 2 - bareContacts G S y
  let cut (y : Fin 67) := if y ∈ U then 1 else 0
  have hO : Y.filter (fun y => y ∈ U) = O := by
    ext y
    simp only [Y, O, U, mem_filter, mem_erase, mem_sdiff]
    tauto
  have hShort : O.card + (∑ y ∈ Y, (q y - cut y)) = ∑ y ∈ Y, q y := by
    have hPoint (y : Fin 67) (hy : y ∈ Y) : cut y + (q y - cut y) = q y := by
      by_cases hyU : y ∈ U
      · obtain ⟨hyH, hy8⟩ := mem_filter.mp hyU
        have hOne := rank_eleven_eight_spoke_high_contacts_le_one c hH hAlpha hyH hy8
        have hMono : bareContacts G S y ≤ bareContacts G H y :=
          card_le_card (filter_subset_filter _ inter_subset_right)
        simp only [cut, if_pos hyU, q]
        omega
      · simp [cut, hyU]
    have h := sum_congr rfl hPoint
    rw [sum_add_distrib] at h
    unfold cut at h
    rw [← sum_filter, hO, sum_const, smul_eq_mul, mul_one] at h
    exact h
  have hDef : (∑ x ∈ S, D x) + (I ∩ U).card = S.card + ∑ x ∈ S, d x := by
    have hEq (x : Fin 67) (hx : x ∈ S) :
        D x + (if x ∈ U then 1 else 0) = 1 + d x := by
      have hsp := c.spokesCap x (mem_inter.mp hx).2
      by_cases h : x ∈ U
      · have hx8 := (mem_filter.mp h).2
        simp [D, d, h, hx8]
      · have hx8 : spokes G H x ≠ 8 := fun hh => h (mem_filter.mpr ⟨(mem_inter.mp hx).2, hh⟩)
        simp only [if_neg h]
        dsimp [D, d]
        omega
    have he := sum_congr rfl hEq
    rw [sum_add_distrib, sum_add_distrib] at he
    have hSelected : (S.filter fun x => x ∈ U) = I ∩ U := by
      ext x
      simp only [S, U, mem_filter, mem_inter]
      tauto
    rw [← sum_filter, hSelected] at he
    simpa using he
  have hOcard : O.card + (if spokes G H u = 8 then 1 else 0) + (I ∩ U).card = U.card := by
    have hPart := card_sdiff_add_card_inter U I
    rw [inter_comm U I] at hPart
    by_cases hu8 : spokes G H u = 8
    · have huMem : u ∈ U \ I := mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH, hu8⟩, huI⟩
      simp only [if_pos hu8, O, card_erase_add_one huMem]
      exact hPart
    · have huNot : u ∉ U \ I := fun h => hu8 (mem_filter.mp (mem_sdiff.mp h).1).2
      simp only [if_neg hu8, O, erase_eq_of_notMem huNot, add_zero]
      exact hPart
  have hBudget := bare_terminal_remaining_excess_cap hI huH huI
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    (fun x hx => c.spokesCap x (mem_inter.mp hx).2) hFloor
  change floor + bareContacts G (I \ H) u + (∑ x ∈ S, D x) +
      (∑ y ∈ Y, (2 - bareContacts G S y)) + bareRemainingExcess G H I u ≤
        5 * I.card + S.card + 2 * H.card at hBudget
  rw [hH] at hBudget
  change floor + bareContacts G (I \ H) u + (∑ x ∈ S, D x) +
      (∑ y ∈ Y, q y) + bareRemainingExcess G H I u ≤ 5 * I.card + S.card + 26 at hBudget
  change floor + U.card + bareContacts G (I \ H) u + (∑ x ∈ S, d x) +
    bareRemainingExcess G H I u + (∑ y ∈ Y, (q y - cut y)) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card
  omega

open Classical in
/-- A non-eight-spoke high obeys the rank-eleven grade-plus-spokes cap 16. -/
theorem rank_eleven_non_eight_grade_spoke_le_sixteen
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) : bareDegree G v + spokes G H v ≤ 16 := by
  have hb := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hs := c.spokesCap v hvH
  by_cases h11 : bareDegree G v = 11
  · have h := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hvH h11
    omega
  · by_cases h10 : bareDegree G v = 10
    · have h := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hvH h10
      omega
    · omega

open Classical in
/-- The five-high profile of a maximum eleven-set retaining six spokes of an
omitted eight-spoke high is impossible once at least six eight-spoke highs exist. -/
theorem rank_eleven_six_eights_no_max_five_highs_six_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card = 5) (hRet : 6 ≤ bareContacts G (I \ H) u)
    (hMany : 6 ≤ (H.filter fun y => spokes G H y = 8).card) : False := by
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
  change 6 ≤ U.card at hMany
  omega

open Classical in
/-- At rank eleven, six retained low spokes force at least five selected highs. -/
theorem rank_eleven_no_max_four_highs_six_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 4) (hRet : 6 ≤ bareContacts G (I \ H) u) : False := by
  classical
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨huH, huI⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  rw [hI11, hH] at hBudget
  have hDef : spokeDeficit G H I ≤ (I ∩ H).card + 1 := by omega
  have hEach : ∀ v ∈ I ∩ H, 3 * bareDegree G v ≤ 27 + 2 * (8 - spokes G H v) := by
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hb : bareDegree G v ≤ 11 := (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
    have hs := c.spokesCap v hvH
    by_cases h11 : bareDegree G v = 11
    · have h := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hvH h11
      omega
    · by_cases h10 : bareDegree G v = 10
      · have h := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hvH h10
        omega
      · omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, ← mul_sum] at hHigh
  change 3 * (∑ v ∈ I ∩ H, bareDegree G v) ≤
    (I ∩ H).card * 27 + 2 * spokeDeficit G H I at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  have hCards := card_sdiff_add_card_inter I H
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 4 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  omega

open Classical in
/-- If at least six eight-spoke highs exist, a maximum eleven-set with at most
five highs cannot retain six low spokes of an omitted eight-spoke high. -/
theorem rank_eleven_six_eights_no_max_five_or_fewer_six_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card ≤ 5) (hRet : 6 ≤ bareContacts G (I \ H) u)
    (hMany : 6 ≤ (H.filter fun y => spokes G H y = 8).card) : False := by
  by_cases hFive : (I ∩ H).card = 5
  · exact rank_eleven_six_eights_no_max_five_highs_six_retained c hH hAlpha huH hu8 hI hI11 hFive hRet hMany
  · exact rank_eleven_no_max_four_highs_six_retained c hH hAlpha huH hI hI11 (by omega) hRet

open Classical in
/-- With six eight-spoke highs, an independent ten-set with at most three highs
cannot retain seven low spokes of an omitted eight-spoke high. -/
theorem rank_eleven_six_eights_no_ten_three_highs_seven_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card ≤ 3) (hRet : 7 ≤ bareContacts G (I \ H) u)
    (hMany : 6 ≤ (H.filter fun y => spokes G H y = 8).card) : False := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let k := (I ∩ U).card
  let δ := ∑ v ∈ S, (7 - spokes G H v)
  have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    exact rank_eleven_six_eights_no_max_five_or_fewer_six_retained c hH hAlpha huH hu8 hJ hJ11
      (by omega) (by omega) hMany
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hAll : bareContacts G (I \ H) u ≤ bareContacts G I u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hEx : 5 ≤ ∑ v ∈ univ \ I, (bareContacts G I v - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hEach : ∀ v ∈ S, bareDegree G v ≤ 11 := by
    intro v hv
    exact (bare_degree_le_independence_number G v).trans (le_of_eq hAlpha)
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hPart
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change S.card ≤ 3 at hWidth
  have hThree : S.card = 3 := by omega
  have hSum : (∑ v ∈ S, bareDegree G v) = 33 := by omega
  have hAll11 : ∀ v ∈ S, bareDegree G v = 11 := by
    intro v hv
    have hDef : (∑ x ∈ S, (11 - bareDegree G x)) = 0 := by
      have hSumEq : (∑ x ∈ S, (bareDegree G x + (11 - bareDegree G x))) = S.card * 11 := by
        calc
          _ = ∑ _x ∈ S, (11 : ℕ) := by
            apply sum_congr rfl
            intro x hx
            have h := hEach x hx
            omega
          _ = _ := by simp
      rw [sum_add_distrib, hSum, hThree] at hSumEq
      omega
    have hTerm := single_le_sum (s := S) (f := fun x => 11 - bareDegree G x)
      (fun _ _ => Nat.zero_le _) hv
    have hCap := hEach v hv
    omega
  have hk0 : k = 0 := by
    have hEmpty : I ∩ U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hvU := (mem_inter.mp hv).2
      have hvS : v ∈ S := mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp hvU).1⟩
      have hb := hAll11 v hvS
      have hc := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha (mem_inter.mp hvS).2 hb
      have hs := (mem_filter.mp hvU).2
      omega
    change (I ∩ U).card = 0
    simp [hEmpty]
  have hDelta : 6 ≤ δ := by
    have heach : ∀ v ∈ S, 2 ≤ 7 - spokes G H v := by
      intro v hv
      have h := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha (mem_inter.mp hv).2 (hAll11 v hv)
      omega
    have h := sum_le_sum heach
    rw [sum_const, smul_eq_mul, hThree] at h
    exact h
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hI huH huI hFloor
  simp only [hu8, if_pos] at hMark
  change 63 + U.card + bareContacts G (I \ H) u + δ + _ + _ ≤ 5 * I.card + 26 + 1 + 2 * k at hMark
  change 6 ≤ U.card at hMany
  omega

open Classical in
/-- At least six eight-spoke highs force every other high to meet the low bare
spokes of each eight-spoke high. -/
theorem rank_eleven_six_eights_high_meets_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvu : v ≠ u)
    (hMany : 6 ≤ (H.filter fun y => spokes G H y = 8).card) :
    ∃ x ∈ (lows H).filter (Bare G u), G.Adj v x := by
  classical
  by_contra hMiss
  have hMiss' : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x := by simpa using hMiss
  let C := (lows H).filter (Bare G u)
  let I := insert v C
  have hCcard : C.card = 8 := by simpa [C, spokes, lows, bareContacts] using hu8
  have hCind : G.IsIndepSet C := by simpa [C] using bareNeighbors_independent G (lows H) u
  have hCLow (x : Fin 67) (hx : x ∈ C) : x ∉ H := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hvC : v ∉ C := fun h => hCLow v h hvH
  have hIind : G.IsIndepSet I := indep_insert_of_misses hCind hMiss'
  have hI9 : I.card = 9 := by dsimp [I]; rw [card_insert_of_notMem hvC, hCcard]
  have huI : u ∉ I := by
    intro h
    rcases mem_insert.mp h with huv | huC
    · exact hvu huv.symm
    · exact hCLow u huC huH
  have hWidth : (I ∩ H).card = 1 := by
    have hEq : I ∩ H = {v} := by
      ext x
      simp only [I, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact hx
        · exact (hCLow x hx hxH).elim
      · intro hx
        subst x
        exact ⟨Or.inl rfl, hvH⟩
    rw [hEq, card_singleton]
  have hRet : 8 ≤ bareContacts G (I \ H) u := by
    have hSub : C ⊆ (I \ H).filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hx, hCLow x hx⟩, (mem_filter.mp hx).2⟩
    have hc := card_le_card hSub
    change 8 ≤ ((I \ H).filter (Bare G u)).card
    omega
  have hNotLocal : ¬ OrdinaryLocal G I := by
    intro hLocal
    have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hIind hLocal hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hIind
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    have hHigh := sum_le_sum (s := I ∩ H) (fun x hx =>
      (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha))
    rw [sum_const, smul_eq_mul, hWidth] at hHigh
    have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter I H
    have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hIind hNotLocal
  have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
  have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
  have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  exact rank_eleven_six_eights_no_ten_three_highs_seven_retained c hH hAlpha huH hu8 hJ hJ10
    (by omega) (by omega) hMany

open Classical in
/-- With at least six eight-spoke highs, every such high is ordinarily isolated
within the high set. -/
theorem rank_eleven_six_eights_ordinary_high_isolation
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H)
    (hMany : 6 ≤ (H.filter fun y => spokes G H y = 8).card) : ¬ G.Adj u v := by
  intro huv
  obtain ⟨x, hx, hvx⟩ := rank_eleven_six_eights_high_meets_spokes c hH hAlpha huH hu8 hvH huv.ne.symm hMany
  exact (mem_filter.mp hx).2.2 ⟨v, huv.symm, hvx⟩

#print axioms rank_eleven_six_eights_high_meets_spokes
#print axioms rank_eleven_six_eights_ordinary_high_isolation
#print axioms rank_eleven_six_eights_no_ten_three_highs_seven_retained
#print axioms rank_eleven_no_max_four_highs_six_retained
#print axioms rank_eleven_six_eights_no_max_five_or_fewer_six_retained
#print axioms rank_eleven_non_eight_grade_spoke_le_sixteen
#print axioms rank_eleven_six_eights_no_max_five_highs_six_retained
#print axioms rank_eleven_eight_spoke_high_contacts_le_one
#print axioms rank_eleven_marked_budget_with_shortages
end Erdos151.Order67