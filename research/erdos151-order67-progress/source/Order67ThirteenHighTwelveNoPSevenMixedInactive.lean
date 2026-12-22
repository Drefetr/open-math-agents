import Order67ThirteenHighTwelveNoPSevenMixedCycleFinish


/-! Inactive grade-ten centers in the mixed seven-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_seven_inactive_ten_six_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u : Fin 67} (hu : u ∈ H) (hu6 : spokes G H u = 6)
    (hb : bareDegree G u = 10)
    (hInactive : bareContacts G (H.filter (fun y => spokes G H y = 8)) u = 0) : False := by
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
  have hSL : S.card ≤ 4 + 2 * m := by
    change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
    omega
  have hR : 6 ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hC6 : C.card = 6 := by change (A \ H).card = 6; omega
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
    have hm := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hu huJ hf
    change f + U.card + r + δ + _ + _ ≤ 5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hm
    rw [if_neg (by omega : spokes G H u ≠ 8)] at hm
    omega
  have hA0 : A ∩ U = ∅ := by
    apply card_eq_zero.mp
    change ((univ.filter (Bare G u)) ∩ U).card = 0
    have he : (univ.filter (Bare G u)) ∩ U = U.filter (Bare G u) := by ext x; simp [and_comm]
    rw [he]
    exact hInactive
  have hK : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨hxJ,fun hxA => ?_⟩
      have hh : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,hxU⟩
      rw [hA0] at hh
      exact notMem_empty x hh
    exact (card_le_card hSub).trans hGain
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 := by omega
  rcases hRank with h | h | h
  · have hf := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal h
    change 63 ≤ effective G J at hf
    have hm := hMark 63 hf
    have hDef : δ = 0 := by omega
    have hHigh (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 := by
      have hxH := (mem_inter.mp hx).2
      have he := single_le_sum (s := S) (f := fun y => 7 - spokes G H y)
        (fun _ _ => Nat.zero_le _) hx
      change 7 - spokes G H x ≤ δ at he
      have hs := ctx.spokesCap x hxH
      by_cases h8 : spokes G H x = 8
      · have hEnv := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
        omega
      · have h7 : spokes G H x = 7 := by omega
        have h10 := rank_twelve_no_p_seven_mark_grade_le_ten ctx hH hAlpha hP hCount hxH
        by_contra! hn
        exact rank_twelve_no_p_seven_grade_ten_seven_impossible ctx hH hAlpha hP hCount hxH h7 (by omega)
    have hHighSum := sum_le_sum hHigh
    have hLowSum := sum_le_sum (s := J \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHighSum hLowSum
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
    change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hPart
    omega
  · have hf := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h
    have hm := hMark 74 hf
    omega
  · have hf := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h
    have hm := hMark 84 hf
    omega
#print axioms rank_twelve_no_p_seven_inactive_ten_six_impossible

end Erdos151.Order67.ThirteenHighThirteen
