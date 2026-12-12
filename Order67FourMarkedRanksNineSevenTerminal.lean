import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67FourMarkedRanksRaw

/-! A (9,7) high has a width-eight twelve-set successor under four isolated hubs. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem four_isolated_nine_seven_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) (hb : bareDegree G u = 9) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 8 ∧ bareContacts G (J \ H) u = 4 ∧
      bareRow G u ∩ H ⊆ J ∧ (J ∩ U).card = 4 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 2 ∧
      88 ≤ ∑ x ∈ J, bareDegree G x := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have hA9 : A.card = 9 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hAI
  obtain ⟨hSize,hLost,hGain⟩ := enlargement_chain_bounds hChain
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  have hTop := hJ.card_le_indepNum.trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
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
  have hAllR : 9 ≤ bareContacts G J u + m := by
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
  have hU4 : U.card = 4 := hCount
  have hNoMixed (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8)
      (w : Fin 67) (hw : w ∈ H) (_hw8 : spokes G H w ≠ 8) : ¬ Bare G v w :=
    fun h => hIso v hv hv8 w hw h.1
  have hK : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
      exact mem_sdiff.mpr ⟨hxJ,fun hxA => hIso x hxH hx8 u hu (mem_filter.mp hxA).2.1.symm⟩
    exact (card_le_card hSub).trans hGain
  have hMark (f : ℕ) (hf : f ≤ effective G J) : f + r + δ ≤ 5 * J.card + 18 + 3 * k := by
    have hh := isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP hIso hJ hu huJ
    change effective G J + r + δ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k +
      (if spokes G H u = 8 then 2 else 0) at hh
    rw [hU4,if_neg (by omega : spokes G H u ≠ 8)] at hh
    omega
  have hK4 : k ≤ 4 := (card_le_card inter_subset_right).trans hU4.le
  have hRaw := four_isolated_double_raw_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  change 2 * B + 2 * k ≤ 10 * J.card + 8 * S.card + δ at hRaw
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRetL : r ≤ (J \ H).card := card_filter_le _ _
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h | h
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
    have hm := hMark 52 hf
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hm := hMark 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hm := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := hMark 84 hf
    have ht : S.card = 8 := by omega
    have hr : r = 4 := by omega
    have hKeep : A ∩ H ⊆ J := by
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      omega
    exact ⟨J,hJ,hLocal,huJ,h,ht,hr,hKeep,(show k = 4 by omega),(show δ ≤ 2 by omega),by omega⟩
  · have hMax := few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      (by omega : U.card ≤ 5) hJ h hu huJ
    change r ≤ 1 at hMax
    omega

#print axioms four_isolated_nine_seven_terminal
end Erdos151.Order67.FourMarkedRanks