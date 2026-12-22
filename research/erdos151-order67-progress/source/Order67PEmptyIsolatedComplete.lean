import Order67PEmptyLargeIsolation
import Order67PEmptyTenMixedComplete

/-! Closing the isolated eight-spoke branch with at most four other highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_isolated_eight_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hCount : 9 ≤ (H.filter (fun v => spokes G H v = 8)).card)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) : False := by
  apply isolated_eight_spoke_contradiction_of_marked_cap hG hNo14 hH hAlpha hCount hIso
  intro u hu hu8 J hJ huJ hr
  let U := H.filter (fun v => spokes G H v = 8)
  let X := H \ U
  let s := (J ∩ X).card
  have hX : X.card ≤ 4 := by
    change (H \ U).card ≤ 4
    have hSub : U ⊆ H := filter_subset _ _
    rw [card_sdiff_of_subset hSub, hH]
    exact Nat.sub_le_sub_left hCount 13
  have hs : s ≤ X.card := card_le_card inter_subset_right
  have hResidual : (X.card - s) * min 2 s ≤ s + 2 := by
    have hs4 : s ≤ 4 := hs.trans hX
    interval_cases s <;> norm_num <;> omega
  have hm := noP_isolated_eight_spoke_marked_cap hH hSpokes hLow hJ
    (fun v hv hv8 w hw _ => hIso v hv hv8 w hw) hX hu hu8 huJ
  change effective G J + bareContacts G (J \ H) u ≤
    5 * J.card + 3 * (J ∩ H).card + 2 + (X.card - s) * min 2 s - s at hm
  omega

open Classical in
theorem noP_at_least_ten_eight_spoke_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 10 ≤ (H.filter (fun v => spokes G H v = 8)).card) : False := by
  apply noP_isolated_eight_spoke_impossible hG hNo14 hH hLow hSpokes hAlpha
    (by omega : 9 ≤ (H.filter (fun v => spokes G H v = 8)).card)
  by_cases hTen : (H.filter (fun v => spokes G H v = 8)).card = 10
  · exact noP_ten_eight_spoke_highs_isolated hG hNo14 hH hLow hSpokes hAlpha hP hTen
  · exact noP_large_eight_spoke_highs_isolated hG hNo14 hH hLow hSpokes hAlpha hP
      (by omega)

#print axioms noP_isolated_eight_spoke_impossible
#print axioms noP_at_least_ten_eight_spoke_impossible

open Classical in
theorem noP_eight_spoke_count_range
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) :
    let U := H.filter fun v => spokes G H v = 8
    4 ≤ U.card ∧ U.card ≤ 9 := by
  let U := H.filter fun v => spokes G H v = 8
  obtain ⟨I,hMax⟩ := G.exists_isNIndepSet_indepNum
  have hProfile := (thirteen_thirteen_profile hG hNo14 hH hAlpha hLow hSpokes
    hMax.isIndepSet (hMax.card_eq.trans hAlpha)).2.2
  have hSub : (I ∩ H).filter (fun v => spokes G H v = 8) ⊆ U := by
    intro v hv
    obtain ⟨hv,hv8⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(mem_inter.mp hv).2,hv8⟩
  have hLower := card_le_card hSub
  change 4 ≤ U.card ∧ U.card ≤ 9
  refine ⟨by omega, ?_⟩
  by_contra! hUpper
  exact noP_at_least_ten_eight_spoke_impossible hG hNo14 hH hLow hSpokes hAlpha hP
    (by change 10 ≤ U.card; omega)

open Classical in
theorem noP_nine_exists_mixed_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun v => spokes G H v = 8)).card = 9) :
    ∃ u ∈ H, spokes G H u = 8 ∧ ∃ v ∈ H, spokes G H v ≠ 8 ∧ G.Adj u v := by
  by_contra h
  apply noP_isolated_eight_spoke_impossible hG hNo14 hH hLow hSpokes hAlpha hCount.ge
  apply noP_eight_spoke_isolated_of_no_mixed_edges hG hNo14 hH hLow hSpokes hAlpha hP
    hCount.ge (by omega)
  intro u hu hu8 v hv hv8 huv
  exact h ⟨u,hu,hu8,v,hv,hv8,huv⟩

#print axioms noP_eight_spoke_count_range
#print axioms noP_nine_exists_mixed_edge

end Erdos151.Order67.ThirteenHighThirteen
