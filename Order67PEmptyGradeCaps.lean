import Order67PEmptyNoGradeTwelve

/-! The empty-P grade caps at counts nine and higher. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
theorem noP_grade_caps_of_nine_eight_spoke_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 9 ≤ (H.filter (fun y => spokes G H y = 8)).card) :
    (∀ u ∈ H, bareDegree G u ≤ 11) ∧
      ∀ u ∈ H, 6 ≤ spokes G H u → bareDegree G u ≤ 10 := by
  have hGrade (u : Fin 67) (hu : u ∈ H) : bareDegree G u ≤ 11 := by
    have hTop := (bare_degree_le_independence_number G u).trans_eq hAlpha
    have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hu
    have h12 := noP_bare_grade_ne_twelve_of_nine_eight_spoke_highs
      hG hNo14 hH hLow hSpokes hAlpha hP hCount hu
    omega
  refine ⟨hGrade, ?_⟩
  intro u hu hc
  by_contra! h
  have hb : bareDegree G u = 11 := by have := hGrade u hu; omega
  have hc6 : spokes G H u = 6 := by
    have := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hu
    omega
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA11 : A.card = 11 := (bare_row_card u).trans hb
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hAS : (A ∩ H).card = 5 := by omega
  have hAL : (A \ H).card = 6 := by
    have hPart := card_sdiff_add_card_inter A H
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements
    (bare_row_independent (G := G) u)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let S := J ∩ H
  have hRetain : 6 ≤ r + m := by
    let C := A \ H
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    have hC6 : C.card = 6 := hAL
    omega
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hRawContact : 11 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  have hCountU : 9 ≤ U.card := hCount
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + U.card + r ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hJ
      hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + _ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  have hU9 (x : Fin 67) (hx : x ∈ J ∩ U) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
  have hSubU : J ∩ U ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hHigh : (∑ x ∈ S, bareDegree G x) + 2 * k ≤ 11 * S.card := by
    have h9 := sum_le_sum hU9
    have h11 := sum_le_sum (s := S \ (J ∩ U))
      (fun x hx => hGrade x (mem_inter.mp (mem_sdiff.mp hx).1).2)
    rw [sum_const, smul_eq_mul] at h9 h11
    have hSum := sum_sdiff (f := bareDegree G) hSubU
    have hPart := card_sdiff_add_card_inter S (J ∩ U)
    rw [inter_eq_right.mpr hSubU] at hPart
    change _ ≤ k * 9 at h9
    change (S \ (J ∩ U)).card + k = S.card at hPart
    omega
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLowSum
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hSum := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSum
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSum
  change S.card + _ ≤ (A ∩ H).card + 2 * m at hWidth
  have hRank : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have := hMark 84 hf
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have := hMark 95 hf
    omega

#print axioms noP_grade_caps_of_nine_eight_spoke_highs

end Erdos151.Order67.ThirteenHighThirteen
