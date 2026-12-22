import Order67PEmptyNineMixedTerminal
import Order67PEmptyLowIndependence

/-! The grade-ten seven-spoke row at nine eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_nine_seven_spoke_grade_ne_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≠ 10 := by
  intro hb
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA10 : A.card = 10 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hAI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hSL : S.card ≤ 3 + 2 * m := by change (J ∩ H).card ≤ _; omega
  have hR : 7 ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC7 : C.card = 7 := by change (A \ H).card = 7; omega
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPartC := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hAllR : 10 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hU9 : U.card = 9 := hCount
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 9 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge
  have hRaw := noP_double_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * S.card + δ at hRaw
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have := hMark 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have := hMark 84 hf
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hm := hMark 95 hf
    have hSub : J ∩ U ⊆ S := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hs : k ≤ S.card := card_le_card hSub
    have hS9 : S.card = 9 := by omega
    have hEq : J ∩ U = S := eq_of_subset_of_card_le hSub (by change S.card ≤ k; omega)
    exact noP_exclude_nine_selected_hubs_of_grade_caps_and_low_purity
      hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear hJ h
      (fun x hx => by
        have hxU : x ∈ J ∩ U := by rw [hEq]; exact hx
        exact (mem_filter.mp (mem_inter.mp hxU).2).2) hS9 hCount
      (noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP)

#print axioms noP_nine_seven_spoke_grade_ne_ten

open Classical in
theorem noP_nine_mixed_terminal_twelve
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 9)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ (J ∩ U).card = 6 ∧
      bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 1 := by
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hProfile⟩ :=
    noP_nine_mixed_terminal_profiles hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv hv8 huv
  rcases hProfile with h | ⟨_,ht,hk,_,hZero⟩
  · exact ⟨J,hJ,hLocal,hvJ,huJ,h⟩
  · exfalso
    apply noP_nine_maximum_mixed_profile_false_of_low_purity
      hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP)
      hu hu8 hJ ht hk
    · omega
    · omega

#print axioms noP_nine_mixed_terminal_twelve

end Erdos151.Order67.ThirteenHighThirteen
