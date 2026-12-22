import Order67ThirteenHighElevenFiveIsolateTerminalFourHubs

/-! Exact grades of the two non-isolate anchors. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open Classical

/-- The four-hub isolate terminal has two remaining selected highs, both of
exact profile (10,4). -/
theorem rank_eleven_five_eights_isolate_terminal_two_exact_ten_four
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 5 ≤ bareContacts G (I \ H) u)
    (hWidth : (I ∩ H).card ≤ 6) :
    ∀ x ∈ (I ∩ H) \ (H.filter fun y => spokes G H y = 8),
      bareDegree G x = 10 ∧ spokes G H x = 4 := by
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let X := S \ U
  have hFour := rank_eleven_five_eights_isolate_terminal_selects_four c hH hAlpha hMany
    huH hu8 hI hI11 hRet hWidth
  have hRaw := rank_eleven_five_eights_isolate_terminal_four_hub_raw_sum c hH hAlpha hMany
    huH hu8 hI hI11 hRet hWidth hFour
  have hWidthExact := rank_eleven_five_eights_isolate_terminal_exact_width c hH hAlpha hMany
    huH hu8 hI hI11 hRet hWidth
  have hW : S.card = 6 := by simpa [S] using hWidthExact.1
  have hTset : S ∩ U = I ∩ U := by
    ext x
    simp [S, U]
  have hXcard : X.card = 2 := by
    have hCard := card_sdiff_add_card_inter S U
    have hPart : X.card + (I ∩ U).card = S.card := by
      rw [← hTset]
      simpa [X, S] using hCard
    have hUSelected : (I ∩ U).card = 4 := by simpa [U] using hFour
    omega
  have hGradeTen (x : Fin 67) (hx : x ∈ X) : bareDegree G x = 10 := by
    have hxH : x ∈ H := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hb := (bare_degree_le_independence_number G x).trans (le_of_eq hAlpha)
    have hb11 : bareDegree G x ≠ 11 :=
      rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hxH
    have hOther : ∑ y ∈ X.erase x, bareDegree G y ≤ 10 := by
      have hEach : ∀ y ∈ X.erase x, bareDegree G y ≤ 10 := by
        intro y hy
        have hyH := (mem_inter.mp (mem_sdiff.mp (mem_erase.mp hy).2).1).2
        have hyb := (bare_degree_le_independence_number G y).trans (le_of_eq hAlpha)
        have hy11 : bareDegree G y ≠ 11 :=
          rank_eleven_five_eights_no_bare_degree_eleven c hH hAlpha hMany hyH
        omega
      have h := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hXcard] at h
      simpa [mul_comm] using h
    have hErase := sum_erase_add X (fun y => bareDegree G y) hx
    rw [hRaw] at hErase
    omega
  have hpos : 0 < bareContacts G (I \ H) u := by omega
  have huI : u ∉ I := TwelveHighUpper.omitted_of_positive_low_contacts hI hpos
  have hLocal := ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hI huH huI hFloor
  have hDeltaUpper : (∑ y ∈ S, (7 - spokes G H y)) ≤ 6 := by
    change 74 + (H.filter fun y => spokes G H y = 8).card +
        bareContacts G (I \ H) u + (∑ y ∈ I ∩ H, (7 - spokes G H y)) +
        bareRemainingExcess G H I u +
        (∑ y ∈ (H \ I).erase u,
          (2 - bareContacts G (I ∩ H) y -
            (if y ∈ H.filter fun z => spokes G H z = 8 then 1 else 0))) ≤
        5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) +
          2 * (I ∩ (H.filter fun y => spokes G H y = 8)).card at hBudget
    rw [hMany, hu8, hFour, hI11] at hBudget
    simp only [if_pos hu8] at hBudget
    simp only [if_true] at hBudget
    have hIContact : 5 ≤ bareContacts G (I \ H) u := hRet
    have hDeltaI : (∑ y ∈ I ∩ H, (7 - spokes G H y)) ≤ 6 := by omega
    simpa [S] using hDeltaI
  have hXdelta : (∑ y ∈ X, (7 - spokes G H y)) =
      (∑ y ∈ S, (7 - spokes G H y)) := by
    have hPart := sum_sdiff (f := fun y => 7 - spokes G H y) (show S ∩ U ⊆ S from inter_subset_left)
    have hSdiff : S \ (S ∩ U) = X := by
      ext y
      simp [S, X, U]
      tauto
    rw [hSdiff] at hPart
    have hTzero : (∑ y ∈ S ∩ U, (7 - spokes G H y)) = 0 := by
      apply sum_eq_zero
      intro y hy
      have hyH := (mem_inter.mp (mem_inter.mp hy).1).2
      have hyU := (mem_inter.mp hy).2
      have hy8 := (mem_filter.mp hyU).2
      simp [hy8]
    rw [hTzero] at hPart
    omega
  have hDeltaXUpper : (∑ y ∈ X, (7 - spokes G H y)) ≤ 6 := by rw [hXdelta]; exact hDeltaUpper
  have hEachLower (x : Fin 67) (hx : x ∈ X) : 3 ≤ 7 - spokes G H x := by
    have hxH : x ∈ H := (mem_inter.mp (mem_sdiff.mp hx).1).2
    have hb := hGradeTen x hx
    have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany hxH hb
    omega
  intro x hx
  have hb := hGradeTen x hx
  have hxErase : x ∈ X := hx
  have hRestLower : 3 ≤ ∑ y ∈ X.erase x, (7 - spokes G H y) := by
    have hEach : ∀ y ∈ X.erase x, 3 ≤ 7 - spokes G H y := by
      intro y hy
      exact hEachLower y (mem_erase.mp hy).2
    have h := sum_le_sum (s := X.erase x) hEach
    rw [sum_const, smul_eq_mul, card_erase_of_mem hxErase, hXcard] at h
    simpa [mul_comm] using h
  have hErase := sum_erase_add X (fun y => 7 - spokes G H y) hxErase
  have hDeltaX' : (∑ y ∈ X, (7 - spokes G H y)) ≤ 6 := by
    simpa [hXdelta] using hDeltaXUpper
  have hRestPlus : (∑ y ∈ X.erase x, (7 - spokes G H y)) +
      (7 - spokes G H x) ≤ 6 := by
    rw [hErase]
    exact hDeltaX'
  have hxDefLower := hEachLower x hx
  have hRestAndRootLower : 6 ≤
      (∑ y ∈ X.erase x, (7 - spokes G H y)) + (7 - spokes G H x) :=
    add_le_add hRestLower hxDefLower
  have hDef : 7 - spokes G H x = 3 := by omega
  have hc := rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany
    (mem_inter.mp (mem_sdiff.mp hx).1 |>.2) hb
  omega

#print axioms rank_eleven_five_eights_isolate_terminal_two_exact_ten_four

end Erdos151.Order67
