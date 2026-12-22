import Order67ThirteenHighElevenFiveNineSevenSecondSuccessorFour

/-! Excluding the forced four-hub terminal in the (9,7) branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical

/-- A four-isolate maximum terminal retaining five spokes would need two
degree-ten non-isolated highs, whose spoke deficits exceed the marked budget. -/
theorem rank_eleven_five_eights_no_nine_seven_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) : False := by
  classical
  obtain ⟨J, hJ, hJ11, hRet, hU4⟩ :=
    rank_eleven_five_eights_nine_seven_second_successor_selects_four
      c hH hAlpha hMany hpH hp9 hp7
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let T := S ∩ U
  let S0 := S \ U
  let Y := (H \ J).erase p
  let O := U \ J
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hpU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    omega
  have hpJ : p ∉ J := by
    have hPos : 0 < bareContacts G (J \ H) p := by omega
    exact TwelveHighUpper.omitted_of_positive_low_contacts hJ hPos
  have hJLocal : OrdinaryLocal G J :=
    ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G J :=
    effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLocal hJ11
  have hEx : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := by
    have h := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpJ⟩)
    have hAll : bareContacts G (J \ H) p ≤ bareContacts G J p :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    (∑ x ∈ univ \ J, (bareContacts G J x - 2)) at hRaw
  have hTotal : 77 ≤ ∑ x ∈ J, bareDegree G x := by rw [hRaw]; omega
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCards
  have hLowCount : 5 ≤ (J \ H).card := by
    have hContactCard : bareContacts G (J \ H) p ≤ (J \ H).card :=
      card_le_card (filter_subset _ _)
    omega
  have hWidth : S.card ≤ 6 := by omega
  have hTset : T = J ∩ U := by
    ext x
    simp [T, S, U, and_assoc, and_left_comm, and_comm]
  have hTcard : T.card = 4 := by simpa [hTset] using hU4
  have hTgrade : ∑ x ∈ T, bareDegree G x = 32 := by
    have hEach : ∀ x ∈ T, bareDegree G x = 8 := by
      intro x hx
      have hxS := (mem_inter.mp hx).1
      have hxU := (mem_inter.mp hx).2
      exact rank_eleven_five_eights_grade_eight c hH hAlpha hMany
        (mem_inter.mp hxS).2 (mem_filter.mp hxU).2
    calc
      _ = ∑ _x ∈ T, (8 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        exact hEach x hx
      _ = 32 := by simp [hTcard]
  have hTcardSplit : S0.card + T.card = S.card := by
    have h := card_sdiff_add_card_inter S U
    simpa [S0, T] using h
  have hHighNo11 : ∀ x ∈ S0, bareDegree G x ≤ 10 := by
    intro x hx
    have hxS := (mem_sdiff.mp hx).1
    have hxH := (mem_inter.mp hxS).2
    have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    by_contra! hb11
    have hbEq : bareDegree G x = 11 := by omega
    exact (rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hxH hbEq).elim
  have hS0Sum : (∑ x ∈ S0, bareDegree G x) ≤ 10 * S0.card := by
    have h := sum_le_sum hHighNo11
    rw [sum_const, smul_eq_mul] at h
    simpa [mul_comm] using h
  have hLow : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    have hEach : ∀ x ∈ J \ H, bareDegree G x ≤ 5 := by
      intro x hx
      exact c.lowGrade x (mem_sdiff.mp hx).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at h
    simpa [mul_comm] using h
  have hPart := sum_sdiff (f := fun x => bareDegree G x)
    (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ J, bareDegree G x at hPart
  have hHighSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show T ⊆ S from inter_subset_left)
  have hSdiff : S \ T = S0 := by
    ext x
    simp [T, S0, S, and_assoc, and_left_comm, and_comm]
    tauto
  rw [hSdiff, hTgrade] at hHighSplit
  have hHighUpper : (∑ x ∈ S, bareDegree G x) ≤ 10 * S0.card + 32 := by omega
  have hRawUpper : (∑ x ∈ J, bareDegree G x) ≤ 47 + 5 * S.card := by
    rw [← hPart]
    omega
  have hWidthExact : S.card = 6 := by omega
  have hHighLower : 52 ≤ ∑ x ∈ S, bareDegree G x := by
    have hLow25 : (∑ x ∈ J \ H, bareDegree G x) ≤ 25 := by
      rw [show (J \ H).card = 5 by omega] at hLow
      simpa using hLow
    omega
  have hS0Lower : 20 ≤ ∑ x ∈ S0, bareDegree G x := by omega
  have hS0Count : S0.card = 2 := by omega
  have hS0Exact : ∑ x ∈ S0, bareDegree G x = 20 := by
    have hUpper := hS0Sum
    rw [hS0Count] at hUpper
    omega
  have hEveryTen : ∀ x ∈ S0, bareDegree G x = 10 := by
    intro x hx
    have hRest : (∑ y ∈ S0.erase x, bareDegree G y) ≤ 10 := by
      have hEach : ∀ y ∈ S0.erase x, bareDegree G y ≤ 10 := by
        intro y hy
        exact hHighNo11 y (mem_erase.mp hy).2
      have h := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hS0Count] at h
      exact h
    have hPart' := sum_erase_add S0 (fun y => bareDegree G y) hx
    have hb := hHighNo11 x hx
    omega
  have hDelta : 6 ≤ δ := by
    have hEach : ∀ x ∈ S0, 3 ≤ 7 - spokes G H x := by
      intro x hx
      have hxS := (mem_sdiff.mp hx).1
      have hxH := (mem_inter.mp hxS).2
      have hb10 := hEveryTen x hx
      have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany hxH hb10
      omega
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hS0Count] at h
    have hSub : S0 ⊆ S := sdiff_subset
    have hDsub := sum_le_sum_of_subset_of_nonneg hSub
      (f := fun x => 7 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
    unfold δ at hDsub
    omega
  have hOsubset : O ⊆ Y := by
    intro q hq
    have hqU := (mem_sdiff.mp hq).1
    have hqJ := (mem_sdiff.mp hq).2
    have hqNe : q ≠ p := by
      intro heq
      subst q
      exact hpU hqU
    exact mem_erase.mpr ⟨hqNe, mem_sdiff.mpr ⟨(mem_filter.mp hqU).1, hqJ⟩⟩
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
  have hOcard : O.card + T.card = 5 := by
    have h := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at h
    simpa [O, T, S, U, hTset, hMany] using h
  have hShort : 1 ≤ ∑ y ∈ Y,
      (2 - bareContacts G S y - (if y ∈ U then 1 else 0)) := by
    have hEachO (q : Fin 67) (hq : q ∈ O) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      rw [hContactZero q hq]
      have hqU : q ∈ U := (mem_sdiff.mp hq).1
      simp [hqU]
    have hSumO : (∑ q ∈ O, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = 1 := by
      calc
        _ = ∑ q ∈ O, (1 : ℕ) := by
          apply sum_congr rfl
          intro q hq
          exact hEachO q hq
        _ = O.card := by simp
        _ = 1 := by omega
    have hSum := sum_le_sum_of_subset_of_nonneg hOsubset
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumO] at hSum
    exact hSum
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hJ hpH hpJ hFloor
  have hpNot8 : spokes G H p ≠ 8 := by omega
  simp only [hpNot8] at hMark
  have hBudget : 74 + 5 + bareContacts G (J \ H) p + δ +
      bareRemainingExcess G H J p +
      (∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) ≤ 89 := by
    simpa [U, S, Y, hMany, hJ11, hU4] using hMark
  have hDeltaUpper : δ ≤ 4 := by omega
  omega

#print axioms rank_eleven_five_eights_no_nine_seven_profile

end Erdos151.Order67
