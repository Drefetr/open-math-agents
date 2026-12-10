import Order67PEmptyEightMixedGrade
import Order67PEmptyEightMixedFiveTerminal


/-! The grade-ten seven-spoke row in the mixed seven-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_seven_mixed_ten_seven_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {v w : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v = 8)
    (hw : w ∈ H) (hw8 : spokes G H w ≠ 8) (hvw : G.Adj v w)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) :
    ∃ (J : Finset (Fin 67)) (m : ℕ), G.IsIndepSet J ∧
      EnlargementChain (bareRow G u) J m ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5 ∧
      bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 ∧
      (∑ x ∈ J, bareDegree G x) = 90 ∧
      (bareRow G u ∩ H ⊆ J) ∧ bareRemainingExcess G H J u = 0 ∧
      (∀ y ∈ (H \ J).erase u,
        (if spokes G H y = 8 then 1 else 2) ≤ bareContacts G (J ∩ H) y) ∧
      (∀ x ∈ J ∩ H, if spokes G H x = 8 then bareDegree G x = 9
        else bareDegree G x = 10 ∧ spokes G H x = 7) ∧
      (∀ y ∉ J, y ≠ u → bareContacts G J y ≤ 2) := by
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
  have hU7 : U.card = 7 := hCount
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 7 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  have hG11 := (noP_grade_caps_of_eight_spoke_count_ge_seven
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).1
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hxH (mem_filter.mp hxU).2
      simp [hxU]
      omega
    · have h11 := hG11 x hxH
      have hn := noP_seven_or_eight_bare_grade_ne_eleven
        hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge (by omega) hxH
      simp [hxU]
      omega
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
    have hk : k = 5 := by omega
    have hr : r = 5 := by omega
    have hd : δ = 0 := by omega
    have hbJ : B = 90 := by omega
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
    have hSatBudget : δ + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) +
        10 ≤ 2 * k := by omega
    have hSat := (noP_eight_mixed_five_saturates (G := G) (H := H) (J := J) (u := u)
      hk hSatBudget).2
    have hEq : (∑ x ∈ S, (bareDegree G x + if x ∈ U then 1 else 0)) = ∑ _x ∈ S, 10 := by
      rw [sum_add_distrib, ← sum_filter, hSel, sum_const, sum_const, smul_eq_mul,
        smul_eq_mul, mul_one]
      omega
    have hGrade := (sum_eq_sum_iff_of_le hEach).mp hEq
    refine ⟨J,m,hJ,hChain,h,ht,hk,hr,hd,hbJ,hKeep,by omega,hSat,?_,?_⟩
    · intro x hx
      have hg := hGrade x hx
      have hdx := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) hx
      change 7 - spokes G H x ≤ δ at hdx
      have hcap := hSpokes x (mem_inter.mp hx).2
      by_cases hx8 : spokes G H x = 8
      · have hxU : x ∈ U := mem_filter.mpr ⟨(mem_inter.mp hx).2,hx8⟩
        simp only [hx8,if_true]
        simp only [if_pos hxU] at hg
        omega
      · have hxU : x ∉ U := fun hm => hx8 (mem_filter.mp hm).2
        simp only [if_neg hx8,if_neg hxU,add_zero] at hg ⊢
        exact ⟨hg,by omega⟩
    · intro y hy hyu
      let e (z : Fin 67) := bareContacts G J z - 2
      let O : Finset (Fin 67) := univ \ J
      have hPart := sum_erase_add O e (show u ∈ O from mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
      have hRawEq := bareDegree_sum_eq_effective_add_excess hJ
      change B = effective G J + ∑ z ∈ O, e z at hRawEq
      have hSum := single_le_sum (s := O.erase u) (f := e) (fun _ _ => Nat.zero_le _)
        (mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨mem_univ _,hy⟩⟩)
      change bareContacts G J y - 2 ≤ _ at hSum
      change _ + (bareContacts G J u - 2) = _ at hPart
      omega
  · have hCap := noP_seven_mixed_maximum_retains_at_most_two
      hG hNo14 hH hLow hSpokes hAlpha hP hCount hv hv8 hw hw8 hvw hJ h hu huJ
    change r ≤ 2 at hCap
    omega

#print axioms noP_seven_mixed_ten_seven_terminal

open Classical in
theorem noP_seven_center_has_at_most_two_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {p : Fin 67} (hp : p ∈ H) :
    bareContacts G (H.filter (fun y => spokes G H y = 8)) p ≤ 2 := by
  let U := H.filter (fun y => spokes G H y = 8)
  let L := U.filter (Bare G p)
  change L.card ≤ 2
  by_contra! h
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hMiss (x : Fin 67) (hx : x ∈ (lows H).filter (Bare G u)) : ¬ G.Adj p x :=
    fun hpx => hpu.2 ⟨x,hpx.symm,(mem_filter.mp hx).2.1.symm⟩
  obtain ⟨J,hJ,_,hpJ,_,_,_,_,hBudget⟩ := noP_seven_or_eight_missed_high_terminal
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge (by omega) huH hu8 hp hMiss
  change _ + _ + _ + U.card + 2 ≤ 2 * (J ∩ U).card at hBudget
  have hSub : L ⊆ U \ J := by
    intro x hx
    obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ hpJ hxJ hpx.1.ne hpx.1⟩
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J] at hPart
  have hLe := card_le_card hSub
  have hU7 : U.card = 7 := hCount
  omega

#print axioms noP_seven_center_has_at_most_two_leaves

end Erdos151.Order67.ThirteenHighThirteen
