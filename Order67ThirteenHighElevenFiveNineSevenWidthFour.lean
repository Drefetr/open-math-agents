import Order67ThirteenHighElevenFiveNineSevenLocalWidth

/-! The remaining local width-four profile for a (9,7) successor. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical

/-- A local ten-set retaining six contacts at a (9,7) center cannot have
width four while selecting at most two of the isolated eight-spoke hubs. -/
theorem rank_eleven_five_eights_no_local_ten_width_four_six_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp7 : spokes G H p = 7) (hI : G.IsIndepSet I)
    (hI10 : I.card = 10) (hLocal : OrdinaryLocal G I)
    (hWidth : (I ∩ H).card = 4)
    (hRet : 6 ≤ bareContacts G (I \ H) p)
    (hSelected : (I ∩ H.filter fun y => spokes G H y = 8).card ≤ 2) : False := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let T := S ∩ U
  let S0 := S \ U
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let Y := (H \ I).erase p
  let O := U \ I
  have hpI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) p)
  have hpU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hEx : 4 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpI⟩)
    have hAll : bareContacts G (I \ H) p ≤ bareContacts G I p :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I +
    (∑ x ∈ univ \ I, (bareContacts G I x - 2)) at hRaw
  have hTotal : 67 ≤ ∑ x ∈ I, bareDegree G x := by rw [hRaw]; omega
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hLow : (∑ x ∈ I \ H, bareDegree G x) ≤ 30 := by
    have hEach : ∀ x ∈ I \ H, bareDegree G x ≤ 5 := by
      intro x hx
      exact c.lowGrade x (mem_sdiff.mp hx).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at h
    rw [hWidth, hI10] at hCards
    omega
  have hSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hSplit
  have hHighLower : 37 ≤ ∑ x ∈ S, bareDegree G x := by omega
  have hU5 : U.card = 5 := hMany
  have hTcard : T.card + S0.card = 4 := by
    have h := card_sdiff_add_card_inter S U
    rw [hWidth] at h
    have hST : S \ U = S0 := by rfl
    rw [hST] at h
    have h' : S0.card + T.card = 4 := by simpa [T, inter_comm] using h
    omega
  have hTset : T = I ∩ U := by
    ext x
    simp [T, S, U, and_assoc, and_left_comm, and_comm]
  have hSelectedT : T.card ≤ 2 := by
    rw [hTset]
    simpa [U] using hSelected
  have hTdegree : ∑ x ∈ T, bareDegree G x = 8 * T.card := by
    have hEach : ∀ x ∈ T, bareDegree G x = 8 := by
      intro x hx
      have hxS := (mem_inter.mp hx).1
      have hxU := (mem_inter.mp hx).2
      exact rank_eleven_five_eights_grade_eight c hH hAlpha hMany
        (mem_inter.mp hxS).2 (mem_filter.mp hxU).2
    calc
      _ = ∑ _x ∈ T, (8 : ℕ) := by apply sum_congr rfl; intro x hx; exact hEach x hx
      _ = _ := by simp [mul_comm]
  have hPoint : ∀ x ∈ S0, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    have hxS := (mem_sdiff.mp hx).1
    have hxH := (mem_inter.mp hxS).2
    have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    by_cases hb11 : bareDegree G x = 11
    · have hc := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hxH hb11
      omega
    · by_cases hb10 : bareDegree G x = 10
      · have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany hxH hb10
        omega
      · omega
  have hS0Bound : (∑ x ∈ S0, bareDegree G x) ≤ 9 * S0.card + δ := by
    have h := sum_le_sum hPoint
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    have hDsub : (∑ x ∈ S0, (7 - spokes G H x)) ≤ δ := by
      unfold δ S0 S
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
    omega
  have hGradeUpper : (∑ x ∈ S, bareDegree G x) ≤ 36 - T.card + δ := by
    have hSdiff : S \ T = S0 := by
      ext x
      simp [T, S0, S, and_assoc, and_left_comm, and_comm]
      tauto
    have hSumSplit := sum_sdiff (f := fun x => bareDegree G x)
      (show T ⊆ S from inter_subset_left)
    rw [hSdiff] at hSumSplit
    have hCount := hTcard
    omega
  have hDeltaGeneral : T.card + 1 ≤ δ := by omega
  have hDelta0 : T.card = 0 → 2 ≤ δ := by
    intro hk0
    by_contra! hδ
    have hNo10or11 : ∀ x ∈ S, bareDegree G x ≤ 9 := by
      intro x hx
      have hTerm := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) hx
      by_cases hb11 : bareDegree G x = 11
      · have hc := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha
          (mem_inter.mp hx).2 hb11
        omega
      · by_cases hb10 : bareDegree G x = 10
        · have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany
            (mem_inter.mp hx).2 hb10
          omega
        · have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
          omega
    have h := sum_le_sum hNo10or11
    rw [sum_const, smul_eq_mul, hWidth] at h
    omega
  have hDelta2 : T.card = 2 → 4 ≤ δ := by
    intro hk2
    have hS0Card : S0.card = 2 := by omega
    have hS0Lower : 21 ≤ ∑ x ∈ S0, bareDegree G x := by
      have hSplit' := sum_sdiff (f := fun x => bareDegree G x)
        (show T ⊆ S from inter_subset_left)
      have hSdiff : S \ T = S0 := by
        ext x
        simp [T, S0, S, and_assoc, and_left_comm, and_comm]
        tauto
      rw [hSdiff, hTdegree, hk2] at hSplit'
      omega
    have hEachLower : ∀ x ∈ S0, 10 ≤ bareDegree G x := by
      intro x hx
      have hxRest : (S0.erase x).card = 1 := by simp [hS0Card, hx]
      have hRest : (∑ y ∈ S0.erase x, bareDegree G y) ≤ 11 := by
        have hEach : ∀ y ∈ S0.erase x, bareDegree G y ≤ 11 := by
          intro y hy
          exact (bare_degree_le_independence_number G y).trans (le_of_eq hAlpha)
        have h := sum_le_sum hEach
        rw [sum_const, smul_eq_mul, hxRest] at h
        exact h
      have hPart' := sum_erase_add S0 (fun y => bareDegree G y) hx
      omega
    have hEachDelta : ∀ x ∈ S0, 2 ≤ 7 - spokes G H x := by
      intro x hx
      have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
      have hLow := hEachLower x hx
      by_cases hb11 : bareDegree G x = 11
      · have hxS := (mem_sdiff.mp hx).1
        have hc := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha
          (mem_inter.mp hxS).2 hb11
        omega
      · have hb10 : bareDegree G x = 10 := by omega
        have hxS := (mem_sdiff.mp hx).1
        have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany
          (mem_inter.mp hxS).2 hb10
        omega
    have h := sum_le_sum hEachDelta
    rw [sum_const, smul_eq_mul, hS0Card] at h
    have hDsub : (∑ x ∈ S0, (7 - spokes G H x)) ≤ δ := by
      unfold δ S0 S
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)
    omega
  have hOsubset : O ⊆ Y := by
    intro q hq
    have hqU := (mem_sdiff.mp hq).1
    have hqK := (mem_sdiff.mp hq).2
    have hqNe : q ≠ p := by
      intro hEq
      subst q
      exact hpU hqU
    exact mem_erase.mpr ⟨hqNe, mem_sdiff.mpr ⟨(mem_filter.mp hqU).1, hqK⟩⟩
  have hContactZero (q : Fin 67) (hq : q ∈ O) : bareContacts G S q = 0 := by
    change (S.filter (Bare G q)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hqU := (mem_sdiff.mp hq).1
    have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
    have hBare := (mem_filter.mp hx).2.1
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp hqU).1 (mem_filter.mp hqU).2 hxH hBare).elim
  have hShort : 5 - T.card ≤ ∑ y ∈ Y,
      (2 - bareContacts G S y - (if y ∈ U then 1 else 0)) := by
    have hOcard : O.card + T.card = 5 := by
      have h := card_sdiff_add_card_inter U I
      rw [inter_comm U I] at h
      have h' : O.card + (I ∩ U).card = 5 := by simpa [O, hU5] using h
      rw [← hTset] at h'
      exact h'
    have hEachO (q : Fin 67) (hq : q ∈ O) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      have hqU : q ∈ U := (mem_sdiff.mp hq).1
      rw [hContactZero q hq]
      simp [hqU]
    have hSumO : (∑ q ∈ O, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = O.card := by
      calc
        _ = ∑ q ∈ O, (1 : ℕ) := by apply sum_congr rfl; intro q hq; exact hEachO q hq
        _ = _ := by simp
    have hSum := sum_le_sum_of_subset_of_nonneg hOsubset
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumO] at hSum
    omega
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hI hpH hpI hFloor
  have hpNot8 : spokes G H p ≠ 8 := by omega
  simp only [hpNot8] at hMark
  have hBudgetFull : 68 + bareContacts G (I \ H) p + δ + bareRemainingExcess G H I p +
      (∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) ≤
      76 + 2 * T.card := by
    simpa [U, S, T, δ, Y, hU5, hI10, hTset] using hMark
  have hBudget : 68 + bareContacts G (I \ H) p + δ +
      (∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) ≤
      76 + 2 * T.card := by omega
  have hK : T.card ≤ 2 := by
    exact hSelectedT
  by_cases hk0 : T.card = 0
  · have hd := hDelta0 hk0
    omega
  · by_cases hk1 : T.card = 1
    · have hd := hDeltaGeneral
      omega
    · have hk2 : T.card = 2 := by omega
      have hd := hDelta2 hk2
      omega

#print axioms rank_eleven_five_eights_no_local_ten_width_four_six_retained

/-- Therefore the ordinary first successor of any (9,7) bare row is also
nonlocal; both successive enlargements are available. -/
theorem rank_eleven_five_eights_nine_seven_ten_successor_not_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ K.card = 10 ∧
      6 ≤ bareContacts G (K \ H) p ∧
      (K ∩ H.filter fun y => spokes G H y = 8).card ≤ 2 ∧ ¬ OrdinaryLocal G K := by
  obtain ⟨K, hK, hK10, hRet, hSelected, hLocalWidth⟩ :=
    rank_eleven_five_eights_nine_seven_successor_local_profile
      c hH hAlpha hMany hpH hp9 hp7
  refine ⟨K, hK, hK10, hRet, hSelected, ?_⟩
  intro hLocal
  have hWidth := hLocalWidth hLocal
  exact rank_eleven_five_eights_no_local_ten_width_four_six_retained
    c hH hAlpha hMany hpH hp7 hK hK10 hLocal hWidth hRet hSelected

#print axioms rank_eleven_five_eights_nine_seven_ten_successor_not_local

end Erdos151.Order67
