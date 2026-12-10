import Order67ThirteenHighElevenFiveNineSevenSecondSuccessor
import Order67ThirteenHighElevenFiveTerminalAtLeastThree

/-! The three-hub branch of the second successor is impossible. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical

private theorem rank_eleven_five_eights_nine_seven_no_terminal_three_hubs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp7 : spokes G H p = 7) (hI : G.IsIndepSet I)
    (hI11 : I.card = 11) (hpI : p ∉ I) (hRet : 5 ≤ bareContacts G (I \ H) p)
    (hSelected : (I ∩ H.filter fun y => spokes G H y = 8).card = 3) : False := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let T := S ∩ U
  let Y := (H \ I).erase p
  let O := U \ I
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hpU : p ∉ U := by
    intro hpu
    have hp8 := (mem_filter.mp hpu).2
    omega
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI
      (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  have hEx : 3 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hpI⟩)
    have hAll : bareContacts G (I \ H) p ≤ bareContacts G I p :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I +
    (∑ x ∈ univ \ I, (bareContacts G I x - 2)) at hRaw
  have hTotal : 77 ≤ ∑ x ∈ I, bareDegree G x := by rw [hRaw]; omega
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hLowCount : 5 ≤ (I \ H).card := by
    have hContactCard : bareContacts G (I \ H) p ≤ (I \ H).card :=
      card_le_card (filter_subset _ _)
    omega
  have hWidth : S.card ≤ 6 := by omega
  have hLow : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    have hEach : ∀ x ∈ I \ H, bareDegree G x ≤ 5 := by
      intro x hx
      exact c.lowGrade x (mem_sdiff.mp hx).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at h
    simpa [mul_comm] using h
  have hPart := sum_sdiff (f := fun x => bareDegree G x)
    (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hPart
  have hTset : T = I ∩ U := by
    ext x
    simp [T, S, U, and_assoc, and_left_comm, and_comm]
  have hTcard : T.card = 3 := by simpa [hTset] using hSelected
  have hOsubset : O ⊆ Y := by
    intro q hq
    have hqU := (mem_sdiff.mp hq).1
    have hqI := (mem_sdiff.mp hq).2
    have hqNe : q ≠ p := by
      intro heq
      subst q
      exact hpU hqU
    exact mem_erase.mpr ⟨hqNe, mem_sdiff.mpr ⟨(mem_filter.mp hqU).1, hqI⟩⟩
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
    have h := card_sdiff_add_card_inter U I
    rw [inter_comm U I] at h
    simpa [O, T, U, hTset, hMany] using h
  have hShort : 2 ≤ ∑ y ∈ Y,
      (2 - bareContacts G S y - (if y ∈ U then 1 else 0)) := by
    have hEachO (q : Fin 67) (hq : q ∈ O) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      have hqU : q ∈ U := (mem_sdiff.mp hq).1
      rw [hContactZero q hq]
      simp [hqU]
    have hSumO : (∑ q ∈ O, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = 2 := by
      calc
        _ = ∑ q ∈ O, (1 : ℕ) := by apply sum_congr rfl; intro q hq; exact hEachO q hq
        _ = O.card := by simp
        _ = 2 := by omega
    have hSum := sum_le_sum_of_subset_of_nonneg hOsubset
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumO] at hSum
    exact hSum
  have hMark := rank_eleven_marked_budget_with_shortages c hH hAlpha hI hpH hpI hFloor
  have hpNot8 : spokes G H p ≠ 8 := by omega
  simp only [hpNot8] at hMark
  have hBudget : 74 + 5 + bareContacts G (I \ H) p + δ +
      bareRemainingExcess G H I p +
      (∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) ≤ 87 := by
    simpa [U, S, Y, hMany, hI11, hTset, hSelected] using hMark
  have hDeltaSmall : δ ≤ 1 := by omega
  have hEachHigh : ∀ x ∈ S, bareDegree G x ≤ 9 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    by_cases hxU : x ∈ U
    · have hGrade := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hxH (mem_filter.mp hxU).2
      omega
    · have hTerm := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) hx
      have hTermSmall : 7 - spokes G H x ≤ 1 := by omega
      by_cases hb11 : bareDegree G x = 11
      · have hc := thirteen_high_eleven_grade_eleven_spokes_le_five c hH hAlpha hxH hb11
        omega
      · by_cases hb10 : bareDegree G x = 10
        · have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany hxH hb10
          omega
        · omega
  have hHighDef : 3 ≤ ∑ x ∈ S, (9 - bareDegree G x) := by
    have hEachT : ∀ x ∈ T, 9 - bareDegree G x = 1 := by
      intro x hx
      have hxS := (mem_inter.mp hx).1
      have hxU := (mem_inter.mp hx).2
      have hxH := (mem_inter.mp hxS).2
      have hx8 := (mem_filter.mp hxU).2
      have hGrade := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hxH hx8
      omega
    have hSumT : (∑ x ∈ T, (9 - bareDegree G x)) = 3 := by
      calc
        _ = ∑ _x ∈ T, (1 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          exact hEachT x hx
        _ = _ := by simp [hTcard]
    have hSub : T ⊆ S := inter_subset_left
    have h := sum_le_sum_of_subset_of_nonneg hSub
      (f := fun x => 9 - bareDegree G x) (fun _ _ _ => Nat.zero_le _)
    rw [hSumT] at h
    exact h
  have hHighDefEq : (∑ x ∈ S, bareDegree G x) +
      (∑ x ∈ S, (9 - bareDegree G x)) = 9 * S.card := by
    have hEach : ∀ x ∈ S, bareDegree G x + (9 - bareDegree G x) = 9 := by
      intro x hx
      have hb := hEachHigh x hx
      omega
    have h := sum_congr rfl hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    simpa [mul_comm] using h
  have hHigh : (∑ x ∈ S, bareDegree G x) + 3 ≤ 9 * S.card := by omega
  have hRawUpper : (∑ x ∈ I, bareDegree G x) ≤ 76 := by
    rw [← hPart]
    omega
  omega

/-- The terminal count is exactly four: three selected isolated hubs would
force raw degree below the rank-eleven effective floor. -/
theorem rank_eleven_five_eights_nine_seven_second_successor_selects_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp9 : bareDegree G p = 9) (hp7 : spokes G H p = 7) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧
      5 ≤ bareContacts G (J \ H) p ∧
      (J ∩ H.filter fun y => spokes G H y = 8).card = 4 := by
  obtain ⟨J, hJ, hJ11, hRet, hLower, hUpper⟩ :=
    rank_eleven_five_eights_nine_seven_second_successor_profile
      c hH hAlpha hMany hpH hp9 hp7
  have hCount : (J ∩ H.filter fun y => spokes G H y = 8).card = 4 := by
    by_contra hNot4
    have hThree : (J ∩ H.filter fun y => spokes G H y = 8).card = 3 := by omega
    have hPos : 0 < bareContacts G (J \ H) p := by omega
    have hpJ : p ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ hPos
    exact rank_eleven_five_eights_nine_seven_no_terminal_three_hubs
      c hH hAlpha hMany hpH hp7 hJ hJ11
      hpJ hRet hThree
  exact ⟨J, hJ, hJ11, hRet, hCount⟩

#print axioms rank_eleven_five_eights_nine_seven_second_successor_selects_four

end Erdos151.Order67
