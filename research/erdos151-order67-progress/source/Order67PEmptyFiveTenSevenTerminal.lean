import Order67PEmptyFiveGradeCap

/-! The grade-ten seven-spoke row in the five-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_five_ten_seven_terminal_with_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) :
    ∃ (J : Finset (Fin 67)) (m : ℕ), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      EnlargementChain (bareRow G u) J m ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      ((J ∩ H.filter (fun y => spokes G H y = 8)).card = 4 ∨
        (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5) ∧
      bareContacts G (J \ H) u = 5 ∧
      90 ≤ (∑ x ∈ J, bareDegree G x) ∧
      (bareRow G u ∩ H ⊆ J) ∧
      ((∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 8 ≤
        2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card) := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA10 : A.card = 10 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hAI
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hSL : S.card ≤ 3 + 2 * m := by
    change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
    omega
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
  have hU5 : U.card = 5 := hCount
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 5 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2
      simp [hxU]
      omega
    · simpa [hxU] using noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hxH
  have hSum := sum_le_sum hEach
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  rw [sum_add_distrib, ← sum_filter, hSel, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, mul_one] at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  have hRaw : B + k ≤ 5 * J.card + 5 * S.card := by
    change (J \ H).card + S.card = J.card at hPart
    change (∑ x ∈ S, bareDegree G x) + k ≤ S.card * 10 at hSum
    omega
  have hkU : k ≤ 5 := (card_le_card inter_subset_right).trans hU5.le
  have hkS : k ≤ S.card := card_le_card (inter_subset_inter (Subset.rfl) (filter_subset _ _))
  have hLowWidth := card_sdiff_add_card_inter J H
  have hrL : r ≤ (J \ H).card := card_le_card (filter_subset _ _)
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    change 63 ≤ effective G J at hf
    omega
  · have hf := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    change 74 ≤ effective G J at hf
    omega
  · have hf := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    change 84 ≤ effective G J at hf
    have hm := hMark 84 hf
    change (J \ H).card + S.card = J.card at hLowWidth
    have ht : S.card = 7 := by omega
    have hk : k = 4 ∨ k = 5 := by omega
    have hr : r = 5 := by omega
    have hbJ : 90 ≤ B := by omega
    have hKeep : A ∩ H ⊆ J := by
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
      omega
    have hFull := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu huJ hf
    change 84 + U.card + r + δ + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hFull
    simp only [hu7,show (7 : ℕ) ≠ 8 by decide,if_false] at hFull
    refine ⟨J,m,hJ,hLocal,hChain,h,ht,hk,hr,hbJ,hKeep,?_⟩
    change δ + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) +
      8 ≤ 2 * k
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have hm := hMark 95 hf
    omega

open Classical in
theorem noP_five_ten_seven_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) :
    ∃ (J : Finset (Fin 67)) (m : ℕ), G.IsIndepSet J ∧
      EnlargementChain (bareRow G u) J m ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      ((J ∩ H.filter (fun y => spokes G H y = 8)).card = 4 ∨
        (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5) ∧
      bareContacts G (J \ H) u = 5 ∧ 90 ≤ (∑ x ∈ J, bareDegree G x) ∧
      (bareRow G u ∩ H ⊆ J) ∧
      ((∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 8 ≤
        2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card) := by
  obtain ⟨J,m,hJ,_hLocal,hChain,hSize,hWidth,hk,hRet,hRaw,hKeep,hSlack⟩ :=
    noP_five_ten_seven_terminal_with_local hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  exact ⟨J,m,hJ,hChain,hSize,hWidth,hk,hRet,hRaw,hKeep,hSlack⟩

#print axioms noP_five_ten_seven_terminal_with_local
#print axioms noP_five_ten_seven_terminal
end Erdos151.Order67.ThirteenHighThirteen
