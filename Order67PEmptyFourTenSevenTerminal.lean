import Order67PEmptyFourElevenSix

/-! The grade-ten seven-spoke row in the four-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_ten_seven_terminal_with_floor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) :
    ∃ (J : Finset (Fin 67)) (m : ℕ), G.IsIndepSet J ∧
      EnlargementChain (bareRow G u) J m ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      H.filter (fun y => spokes G H y = 8) ⊆ J ∧
      bareContacts G (J \ H) u = 5 ∧
      90 ≤ (∑ x ∈ J, bareDegree G x) ∧
      (bareRow G u ∩ H ⊆ J) ∧ (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1 ∧ 84 ≤ effective G J := by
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
  have hU4 : U.card = 4 := hCount
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 4 + r + δ ≤ 5 * J.card + 26 + 2 * k := by
    have hm := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu (by omega : spokes G H u ≠ 8) huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hm
    omega
  obtain ⟨hSoft,hHard⟩ := noP_raw_upper_from_grade_bounds (J := J) hG hNo14 hH hLow hSpokes hAlpha hP
  change B + k ≤ 5 * J.card + 5 * S.card + δ at hSoft
  change B + 3 * k ≤ 5 * J.card + 7 * S.card at hHard
  have hkU : k ≤ 4 := (card_le_card inter_subset_right).trans hU4.le
  have hkS : k ≤ S.card := card_le_card (inter_subset_inter (Subset.rfl) (filter_subset _ _))
  have hLowWidth := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hLowWidth
  have hrL : r ≤ (J \ H).card := card_filter_le _ _
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hm := hMark 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hm := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := hMark 84 hf
    have ht : S.card = 7 := by omega
    have hk : k = 4 := by omega
    have hUall : U ⊆ J := by
      have he : J ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by change U.card ≤ k; omega)
      exact he ▸ inter_subset_left
    have hKeep : A ∩ H ⊆ J := by
      change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      omega
    refine ⟨J,m,hJ,hChain,h,ht,hUall,by omega,by omega,hKeep,?_⟩
    refine ⟨?_,hf⟩
    change δ ≤ 1
    omega
  · have hMax := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      (by omega : U.card ≤ 5) hJ h hu huJ
    change r ≤ 1 at hMax
    omega

open Classical in
theorem noP_four_ten_seven_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) :
    ∃ (J : Finset (Fin 67)) (m : ℕ), G.IsIndepSet J ∧
      EnlargementChain (bareRow G u) J m ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      H.filter (fun y => spokes G H y = 8) ⊆ J ∧
      bareContacts G (J \ H) u = 5 ∧
      90 ≤ (∑ x ∈ J, bareDegree G x) ∧
      (bareRow G u ∩ H ⊆ J) ∧ (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1 := by
  obtain ⟨J,m,hJ,hChain,hn,ht,hU,hr,hRaw,hKeep,hd,_⟩ :=
    noP_four_ten_seven_terminal_with_floor hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  exact ⟨J,m,hJ,hChain,hn,ht,hU,hr,hRaw,hKeep,hd⟩

#print axioms noP_four_ten_seven_terminal_with_floor

#print axioms noP_four_ten_seven_terminal

open Classical in
theorem noP_four_ten_seven_row_avoids_active_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) (hb : bareDegree G u = 10) :
    let U := H.filter fun y => spokes G H y = 8
    G.IsIndepSet U ∧ ∀ v ∈ H, Bare G u v → ∀ z ∈ U, ¬ G.Adj v z := by
  intro U
  obtain ⟨J,_,hJ,_,_,_,hUJ,_,_,hKeep,_⟩ :=
    noP_four_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  refine ⟨hJ.mono hUJ,?_⟩
  intro v hv huv z hz hvz
  have hvJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ v,huv⟩,hv⟩)
  exact hJ hvJ (hUJ hz) hvz.ne hvz

#print axioms noP_four_ten_seven_row_avoids_active_highs
end Erdos151.Order67.ThirteenHighThirteen