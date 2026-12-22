import Order67ThirteenHighElevenFiveIsolateTerminalFourRaw

/-! The marked budget closes the two smaller isolate counts. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical

/-- An isolate-centered terminal retaining five low spokes must select all
four other eight-spoke hubs. -/
theorem rank_eleven_five_eights_isolate_terminal_selects_four
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 5 ≤ bareContacts G (I \ H) u)
    (hWidth : (I ∩ H).card ≤ 6) :
    (I ∩ (H.filter fun y => spokes G H y = 8)).card = 4 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let L := I \ H
  let T := S ∩ U
  let X := S \ U
  have hExact := rank_eleven_five_eights_isolate_terminal_exact_width c hH hAlpha hMany
    huH hu8 hI hI11 hRet hWidth
  have hW : S.card = 6 := by simpa [S] using hExact.1
  have hTset : T = I ∩ U := by
    ext x
    simp [T, S, U]
  have hTcard : T.card = (I ∩ U).card := by rw [hTset]
  have hTlower : 2 ≤ T.card := by simpa [hTset] using hExact.2.1
  have hTupper : T.card ≤ 4 := by simpa [hTset] using hExact.2.2
  have hpos : 0 < bareContacts G (I \ H) u := by omega
  have huI : u ∉ I := TwelveHighUpper.omitted_of_positive_low_contacts hI hpos
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I +
    (∑ x ∈ univ \ I, (bareContacts G I x - 2)) at hRaw
  have hRootEx : 3 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hSub : bareContacts G (I \ H) u ≤ bareContacts G I u :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hContact : 3 ≤ bareContacts G I u - 2 := by omega
    exact hContact.trans h
  have hRawLower : 77 ≤ ∑ x ∈ I, bareDegree G x := by rw [hRaw]; omega
  have hCards := card_sdiff_add_card_inter I H
  rw [hI11, hW] at hCards
  have hLcard : L.card = 5 := by dsimp [L]; omega
  have hLow : (∑ x ∈ L, bareDegree G x) ≤ 25 := by
    have hEach : ∀ x ∈ L, bareDegree G x ≤ 5 := fun x hx => c.lowGrade x (mem_sdiff.mp hx).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hLcard] at h
    simpa [mul_comm] using h
  have hTgrade : (∑ x ∈ T, bareDegree G x) = 8 * T.card := by
    have hEach : ∀ x ∈ T, bareDegree G x = 8 := by
      intro x hx
      have hxH := (mem_inter.mp (mem_inter.mp hx).1).2
      have hxU := (mem_inter.mp hx).2
      exact rank_eleven_five_eights_grade_eight c hH hAlpha hMany hxH (mem_filter.mp hxU).2
    calc
      _ = ∑ x ∈ T, (8 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        exact hEach x hx
      _ = 8 * T.card := by simp [mul_comm]
  have hXcard : X.card + T.card = S.card := by
    have h := card_sdiff_add_card_inter S U
    simpa [X, T, S] using h
  have hHighSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show T ⊆ S from inter_subset_left)
  have hSdiff : S \ T = X := by
    ext x
    simp [S, T, X, U]
    tauto
  rw [hSdiff] at hHighSplit
  have hRawSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show S ⊆ I from by intro x hx; exact (mem_inter.mp hx).1)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hRawSplit
  let Y := (H \ I).erase u
  let O := (U \ I).erase u
  have hOcard : O.card + T.card = 4 := by
    have hCard := card_sdiff_add_card_inter U I
    have hUI : U ∩ I = T := by
      calc
        _ = I ∩ U := inter_comm U I
        _ = T := hTset.symm
    have huO : u ∈ U \ I := mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH, hu8⟩, huI⟩
    have hErase : O.card = (U \ I).card - 1 := by
      rw [← show (U \ I).erase u = O from rfl]
      exact card_erase_of_mem huO
    have hU5 : U.card = 5 := hMany
    have hPos : 0 < (U \ I).card := card_pos.mpr ⟨u, huO⟩
    rw [hUI, hU5] at hCard
    omega
  have hOsub : O ⊆ Y := by
    intro q hq
    have hqE := mem_erase.mp hq
    have hqU := (mem_sdiff.mp hqE.2).1
    have hqI := (mem_sdiff.mp hqE.2).2
    have hqH := (mem_filter.mp hqU).1
    exact mem_erase.mpr ⟨hqE.1, mem_sdiff.mpr ⟨hqH, hqI⟩⟩
  have hContactZero (q : Fin 67) (hq : q ∈ O) : bareContacts G S q = 0 := by
    change (S.filter (Bare G q)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hqU := (mem_sdiff.mp (mem_erase.mp hq).2).1
    have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp hqU).1 (mem_filter.mp hqU).2 hxH (mem_filter.mp hx).2.1).elim
  have hShort : O.card ≤ ∑ q ∈ Y,
      (2 - bareContacts G S q - (if q ∈ U then 1 else 0)) := by
    have heach (q : Fin 67) (hq : q ∈ O) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      rw [hContactZero q hq]
      have hqU : q ∈ U := (mem_sdiff.mp (mem_erase.mp hq).2).1
      simp [hqU]
    have hsum : (∑ q ∈ O, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = O.card := by
      calc
        _ = ∑ q ∈ O, (1 : ℕ) := by
          apply sum_congr rfl
          intro q hq
          exact heach q hq
        _ = _ := by simp
    have hsubset := sum_le_sum_of_subset_of_nonneg hOsub
      (f := fun q => 2 - bareContacts G S q - (if q ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hsum] at hsubset
    exact hsubset
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hI huH huI hFloor
  have hBudget' : 74 + 5 + bareContacts G (I \ H) u +
      (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H I u +
      (∑ q ∈ Y, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) ≤
      5 * I.card + 26 + 1 + 2 * T.card := by
    simpa [Y, U, S, hMany, hu8, hTcard] using hBudget
  have hShortLower : 4 - T.card ≤
      ∑ q ∈ Y, (2 - bareContacts G S q - (if q ∈ U then 1 else 0)) := by
    have hOlower : 4 - T.card ≤ O.card := by omega
    exact hOlower.trans hShort
  have hDelta : 0 ≤ ∑ x ∈ S, (7 - spokes G H x) := by positivity
  have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
  rw [hI11] at hBudget'
  have hDeltaBound : (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 * T.card - 6 := by omega
  have hRawHigh : (∑ x ∈ S, bareDegree G x) ≤ 48 + (∑ x ∈ S, (7 - spokes G H x)) := by
    have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (7 - spokes G H x) := by
      intro x hx
      have hxH := (mem_inter.mp hx).2
      have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
      have hb11 : bareDegree G x ≠ 11 :=
        rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hxH
      by_cases hxU : x ∈ U
      · have hxGrade := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hxH (mem_filter.mp hxU).2
        rw [hxGrade]
        simp
      · by_cases hb10 : bareDegree G x = 10
        · have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany hxH hb10
          have hs : spokes G H x ≤ 7 := by
            have hs0 := c.spokesCap x hxH
            by_contra! hs8
            exact hxU (mem_filter.mpr ⟨hxH, by omega⟩)
          omega
        · by_cases hb9 : bareDegree G x = 9
          · have hs0 := c.spokesCap x hxH
            have hs : spokes G H x ≤ 6 := by
              by_contra! hs7
              have hNot8 : spokes G H x ≠ 8 := by
                intro h8
                exact hxU (mem_filter.mpr ⟨hxH, h8⟩)
              have h7 : spokes G H x = 7 := by omega
              have hb8 := rank_eleven_five_eights_seven_spoke_bare_degree_le_eight
                c hH hAlpha hMany hxH h7
              omega
            omega
          · omega
    have h := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    have hCardS : S.card = 6 := hW
    omega
  have hRawUpper : (∑ x ∈ I, bareDegree G x) ≤ 73 +
      (∑ x ∈ S, (7 - spokes G H x)) := by
    rw [← hRawSplit]
    omega
  have hKcases : T.card = 2 ∨ T.card = 3 ∨ T.card = 4 := by omega
  rcases hKcases with hk2 | hk3 | hk4
  · have hD : (∑ x ∈ S, (7 - spokes G H x)) = 0 := by rw [hk2] at hDeltaBound; omega
    omega
  · have hD : (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 := by rw [hk3] at hDeltaBound; omega
    omega
  · have hTcardEq : T.card = 4 := hk4
    simpa [hTset] using hTcardEq

#print axioms rank_eleven_five_eights_isolate_terminal_selects_four

end Erdos151.Order67
