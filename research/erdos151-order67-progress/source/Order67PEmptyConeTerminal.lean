import Order67ThirteenHighThirteenPEmptyRetention
import Order67TwelveHighUpperRefinedBudget

/-! Retention of the initial high in an empty-P eight-spoke enlargement. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts effective_add_center_excess_le_raw)

open Classical in
theorem noP_eight_spoke_cone_terminal_of_misses
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {u v : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ 10 ≤ J.card ∧ J.card ≤ 13 ∧
      (J ∩ H).card + 17 ≤ 2 * J.card ∧
      17 ≤ J.card + bareContacts G (J \ H) u := by
  let C := (lows H).filter (Bare G u)
  let A := insert v C
  have hC8 : C.card = 8 := hu8
  have hvC : v ∉ C := fun hv => (mem_sdiff.mp (mem_filter.mp hv).1).2 hvH
  have hA9 : A.card = 9 := by
    change (insert v C).card = 9
    rw [card_insert_of_notMem hvC, hC8]
  have hCInd : G.IsIndepSet C := by
    intro x hx y hy _ hxy
    exact (mem_filter.mp hx).2.2 ⟨y, (mem_filter.mp hy).2.1.symm, hxy.symm⟩
  have hAInd : G.IsIndepSet A := indep_insert_of_misses hCInd hMiss
  obtain ⟨J, m, hJ, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hAInd
  obtain ⟨hSize, hLost, _⟩ := enlargement_chain_bounds hChain
  have hTop : J.card ≤ 13 := hJ.card_le_indepNum.trans_eq hAlpha
  have hAHigh : A ∩ H = {v} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxA with rfl | hxC
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (mem_filter.mp hxC).1).2 hxH).elim
    · intro hx
      have e := mem_singleton.mp hx
      subst x
      exact mem_inter.mpr ⟨mem_insert_self _ _, hvH⟩
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hAHigh, card_singleton] at hWidth
  have hCsub : C ⊆ A := subset_insert _ _
  have hLossC : (C \ J).card ≤ m :=
    (card_le_card (sdiff_subset_sdiff_left J hCsub)).trans hLost
  have hCPart := card_sdiff_add_card_inter C J
  have hRetain : (C ∩ J).card ≤ bareContacts G (J \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC, hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxL, hux⟩ := mem_filter.mp hxC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ, (mem_sdiff.mp hxL).2⟩, hux⟩
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hn10 : 10 ≤ J.card := by
    by_contra! h
    have hj9 : J.card = 9 := by omega
    have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal hj9
    have hCentre := effective_add_center_excess_le_raw (H := H) hJ huJ
    have hRaw := independent_bare_sum_high_low_cap hLow (I := J) (r := 13)
      (fun x _ => (bare_degree_le_independence_number G x).trans hAlpha.le)
    have hPart := card_sdiff_add_card_inter J H
    omega
  have hvJ : v ∈ J := by
    by_contra hvOut
    have hLostHigh : ({v} \ J : Finset (Fin 67)) = {v} := by
      ext x
      simp only [mem_sdiff, mem_singleton]
      exact ⟨And.left, fun e => ⟨e, e.symm ▸ hvOut⟩⟩
    have hWidthLost : (J ∩ H).card + 1 ≤ 1 + 2 * m := by
      rw [hLostHigh, card_singleton] at hWidth
      exact hWidth
    have hLowKeep := enlargement_chain_retains_lows hChain
      (show ({v} : Finset (Fin 67)) ⊆ A from singleton_subset_iff.mpr (mem_insert_self _ _))
      hCsub (disjoint_singleton_left.mpr hvC)
    rw [hLostHigh, card_singleton, hC8] at hLowKeep
    have huOut : u ∈ H \ J := mem_sdiff.mpr ⟨huH, huJ⟩
    have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
    rcases hRank with h | h | h | h
    · exact noP_ten_retains_eight_width_le_two hG hNo14 hH hLow hSpokes hAlpha hP
        huOut hJ h (by omega) (by omega)
    · exact noP_eleven_retains_seven_width_le_four_false hG hNo14 hH hLow hSpokes hAlpha hP
        huOut hJ h (by omega) (by omega)
    · exact noP_twelve_retains_six_width_le_six_false hG hNo14 hH hLow hSpokes hAlpha hP
        huOut hJ h (by omega) (by omega)
    · have hr := thirteen_retained_lows_le_four_of_width_eight hG hNo14 hH hLow hSpokes
        hJ h huOut (by omega)
      omega
  exact ⟨J, hJ, hLocal, hvJ, huJ, hn10, hTop, by omega, by omega⟩

#print axioms noP_eight_spoke_cone_terminal_of_misses

open Classical in
theorem noP_eight_spoke_cone_terminal_keeps_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {u v : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (huv : G.Adj u v) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ 10 ≤ J.card ∧ J.card ≤ 13 ∧
      (J ∩ H).card + 17 ≤ 2 * J.card ∧
      17 ≤ J.card + bareContacts G (J \ H) u := by
  apply noP_eight_spoke_cone_terminal_of_misses hG hNo14 hH hLow hSpokes hAlpha hP huH hu8 hvH
  intro x hx hvx
  exact (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩

open Classical in
theorem cone_terminal_raw_ge_floor_add_retained
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67} {floor : ℕ}
    (hI : G.IsIndepSet I) (hu : u ∉ I) (hv : v ∈ I ∩ H)
    (huv : Bare G u v) (hFloor : floor ≤ effective G I) :
    floor + (bareContacts G (I \ H) u - 1) ≤ ∑ x ∈ I, bareDegree G x := by
  have hCap := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hI hu
  simp only [sdiff_empty] at hCap
  have hSub : insert v ((I \ H).filter (Bare G u)) ⊆ I.filter (Bare G u) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨(mem_inter.mp hv).1, huv⟩
    · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
  have hvNot : v ∉ (I \ H).filter (Bare G u) := fun h =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hv).2
  have hR := card_le_card hSub
  rw [card_insert_of_notMem hvNot] at hR
  change bareContacts G (I \ H) u + 1 ≤ bareContacts G I u at hR
  omega

#print axioms cone_terminal_raw_ge_floor_add_retained

end Erdos151.Order67.ThirteenHighThirteen