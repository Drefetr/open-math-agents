import Order67PEmptyFourNoMixedBudget
import Order67PEmptyFourNoMixedStar


/-! Four hubs with no bare mixed edge exclude bare grade eleven. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_no_mixed_no_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≠ 11 := by
  intro hb
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let A := bareRow G u
  have hA11 : A.card = 11 := (bare_row_card u).trans hb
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
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change S.card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
  have hu8 : spokes G H u ≠ 8 := by
    intro he
    have hh := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hu he
    omega
  have huX : u ∈ X := mem_sdiff.mpr ⟨hu,fun h => hu8 (mem_filter.mp h).2⟩
  have hU4 : U.card = 4 := hCount
  have hNo (x : Fin 67) (hx : x ∈ U) (hxA : x ∈ A) : False := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hux := (mem_filter.mp hxA).2
    exact hNoMixed x hxH hx8 u hu hu8 ⟨hux.1.symm,fun ⟨y,hyx,hyu⟩ => hux.2 ⟨y,hyu,hyx⟩⟩
  have hc3 : 3 ≤ spokes G H u := by
    have hSub : A ∩ H ⊆ X.erase u := by
      intro x hx
      obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨(mem_filter.mp hxA).2.1.ne.symm, mem_sdiff.mpr ⟨hxH,fun h => hNo x h hxA⟩⟩
    have hL := card_le_card hSub
    have h9 : X.card = 9 := by
      change (H \ U).card = 9
      rw [card_sdiff_of_subset (filter_subset _ _),hH,hU4]
    rw [card_erase_of_mem huX,h9] at hL
    omega
  have hk : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).1,fun h => hNo x (mem_inter.mp hx).2 h⟩
    exact (card_le_card hSub).trans hGain
  have hk4 : k ≤ 4 := (card_le_card inter_subset_right).trans hU4.le
  have hR : spokes G H u ≤ r + m := by
    let C := A \ H
    have hPart := card_sdiff_add_card_inter A H
    have hCcard : C.card = spokes G H u := by change (A \ H).card = spokes G H u; omega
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
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < r)
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + r + δ ≤ 5 * J.card + 18 + 3 * k + min k (4 - k) := by
    have hm := noP_four_no_mixed_marked_nonhub_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hCount hNoMixed hJ hu hu8 huJ
    change effective G J + r + δ ≤ 5 * J.card + 18 + 3 * k + min k (4 - k) at hm
    omega
  have hIso (hc : spokes G H u = 3) (f : ℕ) (hf : f ≤ effective G J) :
      f + r + δ ≤ 5 * J.card + 18 + 3 * k := by
    have hi := noP_four_no_mixed_star_forces_isolation hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hu hc hb
    have hm := noP_isolated_marked_budget_by_count hG hNo14 hH hLow hSpokes hAlpha hP hi hJ hu huJ
    change effective G J + r + δ ≤ 5 * J.card + 2 * (13 - U.card) + 3 * k +
      (if spokes G H u = 8 then 2 else 0) at hm
    rw [hU4,if_neg hu8] at hm
    omega
  have hRank : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hh := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    by_cases hc : spokes G H u = 3
    · have hh := hIso hc 84 hf
      omega
    · have hh := hMark 84 hf
      have hmin : min k (4 - k) ≤ k := min_le_left _ _
      omega
  · by_cases hc : spokes G H u = 3
    · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
      have hh := hIso hc 95 hf
      omega
    · have hMax := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
        (by omega : U.card ≤ 5) hJ h hu huJ
      change r ≤ 1 at hMax
      omega

#print axioms noP_four_no_mixed_no_eleven
end Erdos151.Order67.ThirteenHighThirteen