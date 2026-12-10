import Order67ThirteenHighElevenFiveIsolateTerminalWidth

/-! Exact width of a five-spoke-retaining isolate terminal. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open Classical

/-- An isolate-centered maximum eleven-set retaining five low spokes has
exactly six high anchors and selects between two and four eight-spoke hubs. -/
theorem rank_eleven_five_eights_isolate_terminal_exact_width
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 5 ≤ bareContacts G (I \ H) u)
    (hWidth : (I ∩ H).card ≤ 6) :
    (I ∩ H).card = 6 ∧
      2 ≤ (I ∩ (H.filter fun y => spokes G H y = 8)).card ∧
      (I ∩ (H.filter fun y => spokes G H y = 8)).card ≤ 4 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let L := I \ H
  let T := S ∩ U
  let X := S \ U
  have hpos : 0 < bareContacts G (I \ H) u := by omega
  have huI : u ∉ I := TwelveHighUpper.omitted_of_positive_low_contacts hI hpos
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hRootEx : 3 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    have hSub : bareContacts G (I \ H) u ≤ bareContacts G I u :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hContact : 3 ≤ bareContacts G I u - 2 := by omega
    exact hContact.trans h
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I +
    (∑ x ∈ univ \ I, (bareContacts G I x - 2)) at hRaw
  have hRawLower : 77 ≤ ∑ x ∈ I, bareDegree G x := by rw [hRaw]; omega
  have hCards := card_sdiff_add_card_inter I H
  rw [hI11] at hCards
  change L.card + S.card = 11 at hCards
  have hLow : (∑ x ∈ L, bareDegree G x) ≤ 5 * L.card := by
    have hEach : ∀ x ∈ L, bareDegree G x ≤ 5 := fun x hx => c.lowGrade x (mem_sdiff.mp hx).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at h
    simpa [mul_comm] using h
  have hTset : T = I ∩ U := by
    ext x
    simp [T, S, U]
  have hTcard : T.card = (I ∩ U).card := by rw [hTset]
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
  have hXgrade : (∑ x ∈ X, bareDegree G x) ≤ 10 * X.card := by
    have hEach : ∀ x ∈ X, bareDegree G x ≤ 10 := by
      intro x hx
      have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
      have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
      have hb11 : bareDegree G x ≠ 11 :=
        rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hxH
      omega
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul] at h
    simpa [mul_comm] using h
  have hHighSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show T ⊆ S from inter_subset_left)
  have hSdiff : S \ T = X := by
    ext x
    simp [S, T, X, U]
    tauto
  rw [hSdiff] at hHighSplit
  have hHighUpper : (∑ x ∈ S, bareDegree G x) ≤ 8 * T.card + 10 * X.card := by omega
  have hRawSplit := sum_sdiff (f := fun x => bareDegree G x)
    (show S ⊆ I from by intro x hx; exact (mem_inter.mp hx).1)
  rw [sdiff_inter_self_left] at hRawSplit
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ I, bareDegree G x at hRawSplit
  have hUpper : (∑ x ∈ I, bareDegree G x) ≤ 55 + 3 * T.card + 5 * X.card := by
    have hLcard : L.card = 11 - S.card := by omega
    have hLow' := hLow
    rw [hLcard] at hLow'
    calc
      _ = (∑ x ∈ L, bareDegree G x) + (∑ x ∈ S, bareDegree G x) := hRawSplit.symm
      _ ≤ 5 * (11 - S.card) + (8 * T.card + 10 * X.card) := add_le_add hLow' hHighUpper
      _ = 55 + 3 * T.card + 5 * X.card := by omega
  have hKlower : 2 ≤ T.card := by
    let Y := (H \ I).erase u
    let O := (U \ I).erase u
    have hU5 : U.card = 5 := hMany
    have hOcard : O.card + T.card = 4 := by
      have hCard := card_sdiff_add_card_inter U I
      have hUI : U ∩ I = T := by
        calc
          _ = I ∩ U := inter_comm U I
          _ = T := hTset.symm
      have hUerase : (U \ I).erase u = O := rfl
      have huO : u ∈ U \ I := by
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨huH, hu8⟩, huI⟩
      have hErase : O.card = (U \ I).card - 1 := by
        rw [← hUerase]
        exact card_erase_of_mem huO
      have hOpos : 0 < (U \ I).card := card_pos.mpr ⟨u, huO⟩
      rw [hUI, hU5] at hCard
      omega
    have hOsub : O ⊆ Y := by
      intro q hq
      have hqErase := mem_erase.mp hq
      have hqU := (mem_sdiff.mp hqErase.2).1
      have hqI := (mem_sdiff.mp hqErase.2).2
      have hqH := (mem_filter.mp hqU).1
      exact mem_erase.mpr ⟨hqErase.1, mem_sdiff.mpr ⟨hqH, hqI⟩⟩
    have hContactZero (q : Fin 67) (hq : q ∈ O) : bareContacts G S q = 0 := by
      change (S.filter (Bare G q)).card = 0
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hqMem := (mem_erase.mp hq).2
      have hqU := (mem_sdiff.mp hqMem).1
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
    have hOlower : 4 - T.card ≤ O.card := by omega
    have hShort' : 4 - T.card ≤
        ∑ q ∈ Y, (2 - bareContacts G S q - (if q ∈ U then 1 else 0)) := hOlower.trans hShort
    have hDelta : 0 ≤ ∑ x ∈ S, (7 - spokes G H x) := by positivity
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    rw [hI11] at hBudget'
    omega
  have hW : S.card = 6 := by
    by_contra hn
    have hWSix : S.card ≤ 6 := by simpa [S] using hWidth
    have hw5 : S.card ≤ 5 := by omega
    have hw5' : T.card + X.card ≤ 5 := by
      calc
        _ = X.card + T.card := Nat.add_comm _ _
        _ = S.card := hXcard
        _ ≤ 5 := hw5
    have hUpper76 : (∑ x ∈ I, bareDegree G x) ≤ 76 := by
      calc
        _ ≤ 55 + 3 * T.card + 5 * X.card := hUpper
        _ ≤ 76 := by
          have hx : X.card ≤ 5 - T.card := by omega
          omega
    omega
  have hKupper' : (I ∩ U).card ≤ 4 :=
    rank_eleven_five_eights_isolate_terminal_selects_at_most_four (I := I) c hH hAlpha hMany
      huH hu8 hI hI11 hRet hWidth
  exact ⟨hW, by simpa [hTset] using hKlower, by simpa [hTset] using hKupper'⟩

#print axioms rank_eleven_five_eights_isolate_terminal_exact_width

end Erdos151.Order67
