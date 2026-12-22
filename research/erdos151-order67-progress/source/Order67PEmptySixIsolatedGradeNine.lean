import Order67PEmptyEightIsolatedGrade

/-! Seven-spoke grade restriction with six ordinarily isolated hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent
  omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
theorem noP_six_isolated_seven_spoke_degree_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 8 := by
  by_contra! hB
  have hb : bareDegree G u = 9 := by have := hGrade u; omega
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  let C := A \ H
  have hU : U.card = 6 := hCount
  have hA : A.card = 9 := (bare_row_card u).trans hb
  have hAS : (A ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hC : C.card = 7 := by
    have hPart := card_sdiff_add_card_inter A H
    change (A \ H).card = 7
    omega
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements
    (bare_row_independent (G := G) u)
  change EnlargementChain A J m at hChain
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let t := (J ∩ H).card
  have ht := enlargement_chain_high_count (H := H) hChain
  change t + _ ≤ (A ∩ H).card + 2 * m at ht
  have hR : 7 ≤ r + m := by
    have hLoss : (C \ J).card ≤ m :=
      (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : C ⊆ A))).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    omega
  have hUnew : J ∩ U ⊆ J \ A := by
    intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
    exact mem_sdiff.mpr ⟨hxJ,fun hxA => hIso x hxH hx8 u hu (mem_filter.mp hxA).2.1.symm⟩
  have hkGain : k ≤ (J \ A).card := card_le_card hUnew
  have hk6 : k ≤ 6 := (card_le_card inter_subset_right).trans_eq hU
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hMark := noP_isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP
    hIso hJ hu huJ
  change effective G J + r + _ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k + _ at hMark
  rw [hU,if_neg (by omega : spokes G H u ≠ 8)] at hMark
  have hRaw := isolated_raw_with_selected_U_discount hLow hGrade hIso (I := J)
  change (∑ x ∈ J, bareDegree G x) + k ≤ 5 * J.card + 4 * t at hRaw
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + t = J.card at hPart
  have hRle : r ≤ (J \ H).card := card_filter_le _ _
  have hTotal : 9 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨hxJ,(mem_filter.mp hxA).2⟩
    have hLe : (A ∩ J).card ≤ bareContacts G J u := card_le_card hSub
    omega
  have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J u - 2) ≤ _ at hEx
  have hRanks : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRanks with hn | hn | hn | hn | hn
  · have : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hn
    omega
  · have : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    omega
  · have : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    omega
  · have : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    omega
  · have : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ hn
    omega

#print axioms noP_six_isolated_seven_spoke_degree_le_eight

end Erdos151.Order67.ThirteenHighThirteen
