import Order67PEmptyEightIsolatedPair
import Order67PEmptyEightIsolation
import Order67PEmptyIsolatedFinish

/-! The holder argument closes the isolated eight-hub branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem noP_eight_isolated_near_set_false
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hSize : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 16 ≤ 2 * I.card)
    (hRetained : 16 ≤ I.card + bareContacts G (I \ H) u) : False := by
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hJSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hJWidth := enlargement_chain_high_count (H := H) hChain
  let R := (I \ H).filter (Bare G u)
  have hRsub : R ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) u := by
    have hRLost := (card_le_card (sdiff_subset_sdiff_left J hRsub)).trans hLost
    have hPart := card_sdiff_add_card_inter R J
    have hSub : R ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxR,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxR
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (R ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hSub
    have hRcard : R.card = bareContacts G (I \ H) u := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let s := (J ∩ X).card
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  let C := ∑ y ∈ X \ J, min (bareContacts G (J ∩ H) y) 2
  have hU : U.card = 8 := hCount
  have hX : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,hU]
  have hs : s ≤ 5 := (card_le_card inter_subset_right).trans_eq hX
  obtain ⟨hEff,hCross⟩ := noP_eight_isolated_marked_crossing_budget
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hJ hu hu8 huJ
  change effective G J + bareContacts G (J \ H) u + s + δ ≤
    5 * J.card + 3 * (J ∩ H).card + 2 + C at hEff
  change C ≤ min (2 * (5 - s)) (s + 2 * δ) at hCross
  have hZero (h : s = 0) : δ = 0 := by
    have hEmpty : J ∩ X = ∅ := card_eq_zero.mp h
    apply sum_eq_zero
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    have hxU : x ∈ U := by
      by_contra hn
      have hxT : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hn⟩⟩
      rw [hEmpty] at hxT
      exact notMem_empty x hxT
    rw [(mem_filter.mp hxU).2]
    decide
  have hCredit : C ≤ s + δ + 3 := by
    have hCapacity := hCross.trans (min_le_left _ _)
    have hSupply := hCross.trans (min_le_right _ _)
    by_cases hz : s = 0
    · have := hZero hz
      omega
    · interval_cases s <;> norm_num at * <;> omega
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with hn | hn | hn | hn | hn
  · have : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hn
    omega
  · have : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    omega
  · have : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    omega
  · obtain ⟨p,hp,q,hq,hpq,hp9,_,hp6,_,hCommon⟩ :=
      noP_eight_isolated_local_twelve_common_hubs hG hNo14 hH hLow hSpokes hAlpha
        hP hCount hIso hJ hLocal hn (by omega) hu hu8 huJ (by omega)
    exact noP_eight_isolated_common_hubs_impossible hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hIso hp hq hpq hp9 hp6 hCommon
  · have := noP_eight_isolated_maximum_retains_at_most_two hG hNo14 hH hLow
      hSpokes hAlpha hP hCount hIso hJ hn hu hu8 huJ
    omega

open Classical in
theorem noP_eight_no_mixed_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      spokes G H v ≠ 8 → ¬ G.Adj u v) : False := by
  have hIso := noP_eight_no_mixed_implies_isolated hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hNoMixed
  apply isolated_eight_spoke_contradiction_of_near_exclusion hG hNo14 hH (by omega) hIso
  intro u hu hu8 J hJ hSize hWidth hKeep
  exact noP_eight_isolated_near_set_false hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hIso hu hu8 hJ hSize (by omega) hKeep

#print axioms noP_eight_isolated_near_set_false
#print axioms noP_eight_no_mixed_impossible

end Erdos151.Order67.ThirteenHighThirteen
