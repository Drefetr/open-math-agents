import Order67ThirteenHighElevenZeroSixSpokeThreeNineSixProfile
import Order67ThirteenHighElevenZeroSixSpokeEightFiveMates
import Order67ThirteenHighElevenZeroSixSpokeThreeNineSix

/-! The three-nine-six terminal profile contradicts the ordinary-large eight-five bound. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_six_spoke_three_nine_six_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hP3 : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 3)
    (u : Fin 67) (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    False := by
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let S := bareRow G u ∩ H
  have huP : u ∈ P := mem_filter.mpr ⟨hu, hu9, hu6⟩
  obtain ⟨hIndP, hSP, hRowsDisjoint, hTerminalSupport⟩ :=
    rank_eleven_six_spoke_three_nine_six_support c hH hAlpha hSp hGrade hP3
  obtain ⟨J, hJ, _, hStep, _, _, _, _, _⟩ :=
    rank_eleven_six_spoke_nine_six_ten_successor c hH hAlpha hSp hGrade hu hu9 hu6
  obtain ⟨hB26, hD3, _⟩ := rank_eleven_six_spoke_three_nine_six_terminals_saturated
    c hH hAlpha hSp hGrade hP3 hu hu9 hu6 hJ hStep
  have hS3 : S.card = 3 := by
    have h := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at h
    omega
  have hN (x : Fin 67) (hx : x ∈ S) (hx9 : bareDegree G x = 9) :
      spokes G H x ≤ 5 := by
    have hxH := (mem_inter.mp hx).2
    have hxP : x ∉ P := by
      intro hxP
      exact (Finset.disjoint_left.mp (hSP u huP) hx hxP)
    have hs := hSp x hxH
    have hNotSix : spokes G H x ≠ 6 := by
      intro hSix
      exact hxP (mem_filter.mpr ⟨hxH, hx9, hSix⟩)
    omega
  have hzExists : ∃ z ∈ S, bareDegree G z ≠ 9 := by
    by_contra! hn
    have hCost (x : Fin 67) (hx : x ∈ S) : 1 ≤ 6 - spokes G H x := by
      have hs := hN x hx (hn x hx)
      omega
    have hEach (x : Fin 67) (hx : x ∈ S) : spokes G H x = 5 := by
      have hOthers := sum_le_sum (s := S.erase x) (f := fun _ => 1)
        (fun y hy => hCost y (mem_of_mem_erase hy))
      rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hx, hS3] at hOthers
      have hErase := sum_erase_add S (fun y => 6 - spokes G H y) hx
      have hsum : (∑ y ∈ S.erase x, (6 - spokes G H y)) + (6 - spokes G H x) = 3 := by
        rw [hErase]
        exact hD3
      have hs := hN x hx (hn x hx)
      have hLower := hCost x hx
      omega
    have hPure (x : Fin 67) (hx : x ∈ S) : PureAt G x ∧ bareDegree G x = 9 := by
      exact ⟨rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade
        (mem_inter.mp hx).2 (hn x hx) (hEach x hx), hn x hx⟩
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact rank_eleven_six_spoke_nine_six_not_pure_old_with_nine_five
      c hH hAlpha hSp hGrade hu hu9 hu6 hPure hx (hEach x hx)
  obtain ⟨z, hz, hz9⟩ := hzExists
  have hTrim : (S.erase z).card = 2 := by rw [card_erase_of_mem hz, hS3]
  obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp hTrim
  have hxE : x ∈ S.erase z := hEq.symm ▸ mem_insert_self _ _
  have hyE : y ∈ S.erase z := hEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hxz := ne_of_mem_erase hxE
  have hyz := ne_of_mem_erase hyE
  have hxS : x ∈ S := mem_of_mem_erase hxE
  have hyS : y ∈ S := mem_of_mem_erase hyE
  have hOld : S = {x, y, z} := by
    calc
      S = insert z (S.erase z) := (insert_erase hz).symm
      _ = {x, y, z} := by rw [hEq]; ext a; simp only [mem_insert, mem_singleton]; tauto
  have hzH := (mem_inter.mp hz).2
  have hzNotP : z ∉ P := by
    intro hzP
    exact (Finset.disjoint_left.mp (hSP u huP) hz hzP)
  have hRowContact (v : Fin 67) (hvP : v ∈ P) (huv : u ≠ v) :
      ∃ a ∈ bareRow G v ∩ H, Bare G z a := by
    let Sv := bareRow G v ∩ H
    obtain ⟨Jv, hJv, _, hStepv, _, _, _, _, _⟩ :=
      rank_eleven_six_spoke_nine_six_ten_successor c hH hAlpha hSp hGrade
        (mem_filter.mp hvP).1 (mem_filter.mp hvP).2.1 (mem_filter.mp hvP).2.2
    have hSvEq := hTerminalSupport v hvP Jv hJv hStepv
    obtain ⟨_, _, hColumnsV⟩ := rank_eleven_six_spoke_three_nine_six_terminals_saturated
      c hH hAlpha hSp hGrade hP3 (mem_filter.mp hvP).1
      (mem_filter.mp hvP).2.1 (mem_filter.mp hvP).2.2 hJv hStepv
    have hzNotSv : z ∉ Sv := by
      intro hzSv
      exact (Finset.disjoint_left.mp (hRowsDisjoint u huP v hvP huv) hz hzSv)
    by_contra hn
    have hNoContact (a : Fin 67) (ha : a ∈ Sv) : ¬ Bare G z a := by
      intro hza
      exact hn ⟨a, ha, hza⟩
    have hzNotJv : z ∉ Jv := by
      intro hzJv
      have hzSel : z ∈ Jv ∩ H := mem_inter.mpr ⟨hzJv, hzH⟩
      have hzUnion : z ∈ Sv ∪ P.erase v := hSvEq ▸ hzSel
      rcases mem_union.mp hzUnion with hzSv | hzOtherP
      · exact hzNotSv hzSv
      · exact hzNotP (mem_of_mem_erase hzOtherP)
    have hzOmitted : z ∈ (H \ Jv).erase v := mem_erase.mpr
      ⟨fun heq => hzNotP (heq ▸ hvP), mem_sdiff.mpr ⟨hzH, hzNotJv⟩⟩
    have hColumns := hColumnsV z hzOmitted
    let T := (Jv ∩ H).filter (Bare G z)
    have hTcard : T.card = 2 := by
      change ((Jv ∩ H).filter (Bare G z)).card = 2
      exact hColumns
    have hTsubset : T ⊆ {u} := by
      intro q hq
      obtain ⟨hqSel, hqBare⟩ := mem_filter.mp hq
      have hqUnion : q ∈ Sv ∪ P.erase v := hSvEq ▸ hqSel
      rcases mem_union.mp hqUnion with hqSv | hqOtherP
      · exact (hNoContact q hqSv hqBare).elim
      · have hqP : q ∈ P := mem_of_mem_erase hqOtherP
        by_cases hqu : q = u
        · simp [hqu]
        · have hqH := (mem_filter.mp hqP).1
          have huq : u ≠ q := fun heq => hqu heq.symm
          have hqBareSymm : Bare G q z :=
            ⟨hqBare.1.symm, fun ⟨w, hwq, hwz⟩ => hqBare.2 ⟨w, hwz, hwq⟩⟩
          have hzSq : z ∈ bareRow G q ∩ H := mem_inter.mpr
            ⟨mem_filter.mpr ⟨mem_univ _, hqBareSymm⟩, hzH⟩
          exact (Finset.disjoint_left.mp (hRowsDisjoint u huP q hqP huq) hz hzSq).elim
    have hTle : T.card ≤ 1 := by
      calc
        T.card ≤ ({u} : Finset (Fin 67)).card := card_le_card hTsubset
        _ = 1 := card_singleton u
    omega
  have hxH := (mem_inter.mp hxS).2
  have hyH := (mem_inter.mp hyS).2
  have hx9 : bareDegree G x = 9 := by
    have hsum := hB26
    have hzx := hGrade z hzH
    have hxx := hGrade x hxH
    have hyy := hGrade y hyH
    have hRewrite : (∑ a ∈ S, bareDegree G a) = bareDegree G x + bareDegree G y + bareDegree G z := by
      rw [hOld, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
      omega
    rw [hRewrite] at hsum
    omega
  have hy9 : bareDegree G y = 9 := by
    have hsum := hB26
    have hzx := hGrade z hzH
    have hxx := hGrade x hxH
    have hyy := hGrade y hyH
    have hRewrite : (∑ a ∈ S, bareDegree G a) = bareDegree G x + bareDegree G y + bareDegree G z := by
      rw [hOld, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
      omega
    rw [hRewrite] at hsum
    omega
  have hz8 : bareDegree G z = 8 := by
    have hsum := hB26
    have hzx := hGrade z hzH
    have hxx := hGrade x hxH
    have hyy := hGrade y hyH
    have hRewrite : (∑ a ∈ S, bareDegree G a) = bareDegree G x + bareDegree G y + bareDegree G z := by
      rw [hOld, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
      omega
    rw [hRewrite] at hsum
    omega
  have hSPokeZ : spokes G H z ≤ 5 := by
    obtain ⟨v, hvP, huv⟩ : ∃ v ∈ P, v ≠ u := by
      have hPminus : 0 < (P.erase u).card := by rw [card_erase_of_mem huP, hP3]; omega
      obtain ⟨v, hv⟩ := card_pos.mp hPminus
      exact ⟨v, mem_of_mem_erase hv, ne_of_mem_erase hv⟩
    obtain ⟨w, hwP, huw⟩ : ∃ w ∈ P, w ≠ u ∧ w ≠ v := by
      have hRemain : 0 < ((P.erase u).erase v).card := by
        have hvP' : v ∈ P.erase u := mem_erase.mpr ⟨huv, hvP⟩
        rw [card_erase_of_mem hvP', card_erase_of_mem huP, hP3]
        omega
      obtain ⟨w, hw⟩ := card_pos.mp hRemain
      have hw' := mem_of_mem_erase hw
      have hwP := mem_of_mem_erase hw'
      have huw : w ≠ u := ne_of_mem_erase hw'
      have hvw : w ≠ v := ne_of_mem_erase hw
      exact ⟨w, hwP, huw, hvw⟩
    obtain ⟨a, haSv, hza⟩ := hRowContact v hvP huv.symm
    obtain ⟨b, hbSw, hzb⟩ := hRowContact w hwP huw.1.symm
    have hab : a ≠ b := by
      intro heq
      subst b
      have hDis := hRowsDisjoint v hvP w hwP huw.2.symm
      exact (Finset.disjoint_left.mp hDis haSv hbSw)
    have hau : a ≠ u := by
      intro heq
      subst a
      exact (Finset.disjoint_left.mp (hSP v hvP) haSv huP)
    have hbu : b ≠ u := by
      intro heq
      subst b
      exact (Finset.disjoint_left.mp (hSP w hwP) hbSw huP)
    have hzu : Bare G z u := by
      have hOldzu : Bare G u z := (mem_filter.mp (mem_inter.mp hz).1).2
      exact ⟨hOldzu.1.symm, fun ⟨q, hqz, hqu⟩ => hOldzu.2 ⟨q, hqu, hqz⟩⟩
    let N := bareRow G z ∩ H
    have hSub : ({u, a, b} : Finset (Fin 67)) ⊆ N := by
      intro q hq
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzu⟩, hu⟩
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hza⟩, (mem_inter.mp haSv).2⟩
      · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzb⟩, (mem_inter.mp hbSw).2⟩
    have hNcard : 3 ≤ N.card := by
      have h := card_le_card hSub
      have hCard : ({u, a, b} : Finset (Fin 67)).card = 3 := by
        rw [card_insert_of_notMem (by simp [hau.symm, hbu.symm]), card_pair hab]
      rw [hCard] at h
      exact h
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) z).1
    change N.card + spokes G H z = bareDegree G z at hCut
    rw [hz8] at hCut
    omega
  have hx5 : spokes G H x = 5 := by
    have hs := hN x hxS hx9
    have hsum := hD3
    have hRewrite : (∑ a ∈ S, (6 - spokes G H a)) =
        (6 - spokes G H x) + (6 - spokes G H y) + (6 - spokes G H z) := by
      rw [hOld, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
      omega
    rw [hRewrite] at hsum
    have hsY := hN y hyS hy9
    have hsZ := hSp z hzH
    omega
  have hy5 : spokes G H y = 5 := by
    have hs := hN y hyS hy9
    have hsum := hD3
    have hRewrite : (∑ a ∈ S, (6 - spokes G H a)) =
        (6 - spokes G H x) + (6 - spokes G H y) + (6 - spokes G H z) := by
      rw [hOld, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
      omega
    rw [hRewrite] at hsum
    have hsX := hN x hxS hx9
    have hsZ := hSp z hzH
    omega
  have hz5 : spokes G H z = 5 := by
    have hsum := hD3
    have hRewrite : (∑ a ∈ S, (6 - spokes G H a)) =
        (6 - spokes G H x) + (6 - spokes G H y) + (6 - spokes G H z) := by
      rw [hOld, sum_insert (by simp [hxy, hxz]), sum_insert (by simp [hyz]), sum_singleton]
      omega
    rw [hRewrite, hx5, hy5] at hsum
    omega
  have hPureX := rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade hxH hx9 hx5
  have hPureY := rank_eleven_six_spoke_nine_five_pure c hH hAlpha hSp hGrade hyH hy9 hy5
  have hEqS : S = {x, y, z} := hOld
  have hLarge := rank_eleven_six_spoke_nine_six_two_pure_old_requires_ordinary_large
    c hH hAlpha hSp hGrade hu hu9 hu6 hEqS hxy hxz hyz hx9 hy9 hPureX hPureY hz8
  have hMates := rank_eleven_six_spoke_eight_five_ordinary_large_two_nine_six_mates
    c hH hAlpha hSp hGrade hzH hz8 hz5 hLarge
  let M := bareRow G z ∩ H
  let Q := M.filter (fun q => bareDegree G q = 9 ∧ spokes G H q = 6)
  have hQsubset : Q ⊆ {u} := by
    intro q hq
    have hqP := (mem_filter.mp hq).2
    have hqPmem : q ∈ P := mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hq).1).2, hqP.1, hqP.2⟩
    have hqH := (mem_inter.mp (mem_filter.mp hq).1).2
    have hzq : Bare G z q := (mem_filter.mp (mem_inter.mp (mem_filter.mp hq).1).1).2
    by_contra hqu
    have hzqSymm : Bare G q z :=
      ⟨hzq.1.symm, fun ⟨w, hwq, hwz⟩ => hzq.2 ⟨w, hwz, hwq⟩⟩
    have hzSq : z ∈ bareRow G q ∩ H := mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _, hzqSymm⟩, hzH⟩
    have huq : u ≠ q := by
      intro heq
      apply hqu
      simp [heq]
    exact (Finset.disjoint_left.mp (hRowsDisjoint u huP q hqPmem huq) hz hzSq)
  have hQcard : Q.card ≤ 1 := by
    have hc := card_le_card hQsubset
    simpa [Q] using hc
  have : 2 ≤ Q.card := hMates
  omega

open Classical in
theorem rank_eleven_grade_nine_six_spokes_at_least_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) :
    4 ≤ (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card := by
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  have hThree := rank_eleven_grade_nine_six_spokes_has_three_nine_six
    c hH hAlpha hSp hGrade
  by_contra hn
  have hP3 : P.card = 3 := by
    change (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 3
    omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨huH, hu9, hu6⟩ := mem_filter.mp hu
  exact rank_eleven_six_spoke_three_nine_six_impossible
    c hH hAlpha hSp hGrade hP3 u huH hu9 hu6

#print axioms rank_eleven_six_spoke_three_nine_six_impossible
#print axioms rank_eleven_grade_nine_six_spokes_at_least_four
end Erdos151.Order67
