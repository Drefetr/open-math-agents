import Order67PEmptySevenIsolatedGrade
import Order67PEmptyEightIsolatedGrade

/-! The only surviving near-spoke terminal in the isolated seven-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
theorem noP_seven_isolated_near_terminal
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hI9 : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 16 ≤ 2 * I.card)
    (hRetain : 16 ≤ I.card + bareContacts G (I \ H) u) :
    ∃ (J : Finset (Fin 67)) (m : ℕ), G.IsIndepSet J ∧
      EnlargementChain I J m ∧ J.card = 12 ∧ (J ∩ H).card = 8 ∧
      5 ≤ (J ∩ H.filter (fun y => spokes G H y = 8)).card ∧
      86 ≤ ∑ x ∈ J, bareDegree G x := by
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  let U := H.filter fun y => spokes G H y = 8
  let C := (I \ H).filter (Bare G u)
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let t := (J ∩ H).card
  let B := ∑ x ∈ J, bareDegree G x
  have hU : U.card = 7 := hCount
  have hR : 16 ≤ J.card + r := by
    have hCsub : C ⊆ I := (filter_subset _ _).trans sdiff_subset
    have hLoss := (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hLost
    have hPart := card_sdiff_add_card_inter C J
    have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIH,hux⟩ := mem_filter.mp hxC
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIH).2⟩,hux⟩
    have hLe : (C ∩ J).card ≤ r := card_le_card hSub
    have hC : C.card = bareContacts G (I \ H) u := rfl
    omega
  have ht := enlargement_chain_high_count (H := H) hChain
  change t + _ ≤ (I ∩ H).card + 2 * m at ht
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hk : k ≤ 6 := by
    have hSub : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hLe := card_le_card hSub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩ : u ∈ U),hU] at hLe
    exact hLe
  have hMark := noP_isolated_marked_budget_by_count
    hG hNo14 hH hLow hSpokes hAlpha hP hIso hJ hu huJ
  rw [if_pos hu8] at hMark
  change effective G J + r + _ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k + 2 at hMark
  have hGrade := noP_seven_isolated_bare_degree_le_nine hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hIso
  have hRaw := isolated_raw_with_selected_U_discount (I := J) hLow hGrade hIso
  change B + k ≤ 5 * J.card + 4 * t at hRaw
  have hEx := effective_add_center_excess_le_raw (H := H) hJ huJ
  change effective G J + (r - 2) ≤ B at hEx
  have hRanks : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRanks with hn | hn | hn | hn | hn
  · have : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hn
    omega
  · have : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    omega
  · have : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    omega
  · have : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    exact ⟨J,m,hJ,hChain,hn,by change t = 8; omega,by change 5 ≤ k; omega,by change 86 ≤ B; omega⟩
  · have : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ hn
    omega

#print axioms noP_seven_isolated_near_terminal

open Classical in
theorem noP_seven_isolated_near_terminal_no_two_impure
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hn : J.card = 12) (ht : (J ∩ H).card = 8)
    (hk : 5 ≤ (J ∩ H.filter (fun y => spokes G H y = 8)).card)
    (hB : 86 ≤ ∑ z ∈ J, bareDegree G z)
    {x y : Fin 67} (hx : x ∈ J ∩ H) (hy : y ∈ J ∩ H) (hxy : x ≠ y)
    (hxBad : ¬ ∀ z, G.Adj x z → Bare G x z)
    (hyBad : ¬ ∀ z, G.Adj y z → Bare G y z) : False := by
  let U := H.filter fun z => spokes G H z = 8
  let Q : Finset (Fin 67) := {x,y}
  let K := J \ Q
  have hGrade := noP_seven_isolated_bare_degree_le_nine hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hIso
  have hEach (z : Fin 67) (hz : z ∈ J ∩ H)
      (hBad : ¬ ∀ w, G.Adj z w → Bare G z w) :
      bareDegree G z ≤ 8 ∧ z ∉ U := by
    have hzH := (mem_inter.mp hz).2
    have hBz : bareDegree G z ≤ 8 := by
      by_contra! h
      have he : bareDegree G z = 9 := by have := hGrade z; omega
      exact hBad (noP_seven_isolated_grade_nine_pure hG hNo14 hH hLow
        hSpokes hAlpha hP hCount hIso hzH he)
    refine ⟨hBz,?_⟩
    intro hzU
    have hz8 := (mem_filter.mp hzU).2
    apply hBad
    intro w hzw
    by_cases hwH : w ∈ H
    · exact False.elim (hIso z hzH hz8 w hwH hzw)
    · exact noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes
        hAlpha hP z hzH hz8 w hwH hzw
  obtain ⟨hx8,hxU⟩ := hEach x hx hxBad
  obtain ⟨hy8,hyU⟩ := hEach y hy hyBad
  have hQ : Q.card = 2 := card_pair hxy
  have hQS : Q ⊆ J ∩ H := by
    intro z hz
    rcases mem_insert.mp hz with rfl | he
    · exact hx
    · obtain rfl := mem_singleton.mp he
      exact hy
  have hQJ : Q ⊆ J := hQS.trans inter_subset_left
  have hKn : K.card = 10 := by
    change (J \ Q).card = 10
    rw [card_sdiff_of_subset hQJ,hn,hQ]
  have hKt : (K ∩ H).card = 6 := by
    have hEq : K ∩ H = (J ∩ H) \ Q := by
      ext z
      simp only [K,mem_inter,mem_sdiff]
      tauto
    rw [hEq,card_sdiff_of_subset hQS,ht,hQ]
  have hKU : K ∩ U = J ∩ U := by
    ext z
    simp only [K,Q,mem_inter,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · exact fun ⟨⟨hzJ,_⟩,hzU⟩ => ⟨hzJ,hzU⟩
    · intro ⟨hzJ,hzU⟩
      exact ⟨⟨hzJ,fun he => he.elim (fun h => hxU (h ▸ hzU)) (fun h => hyU (h ▸ hzU))⟩,hzU⟩
  have hRaw := isolated_raw_with_selected_U_discount (I := K) hLow hGrade hIso
  change (∑ z ∈ K, bareDegree G z) + (K ∩ U).card ≤ 5 * K.card + 4 * (K ∩ H).card at hRaw
  rw [hKn,hKt,hKU] at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) hQJ
  change (∑ z ∈ K, bareDegree G z) + (∑ z ∈ Q, bareDegree G z) = _ at hSplit
  have hPair : (∑ z ∈ Q, bareDegree G z) = bareDegree G x + bareDegree G y := by
    simp [Q,hxy]
  rw [hPair] at hSplit
  change 5 ≤ (J ∩ U).card at hk
  omega

#print axioms noP_seven_isolated_near_terminal_no_two_impure

end Erdos151.Order67.ThirteenHighThirteen
