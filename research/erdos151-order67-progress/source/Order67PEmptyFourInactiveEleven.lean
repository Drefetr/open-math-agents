import Order67PEmptyFourMixedLeaf
import Order67PEmptyFourMaximum


/-! An inactive grade-eleven nonhub cannot have at least four low spokes. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_inactive_grade_eleven_spokes_le_three
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u : Fin 67} (hu : u ∈ H) (hb : bareDegree G u = 11)
    (hInactive : ∀ x ∈ H, spokes G H x = 8 → ¬ Bare G u x) :
    spokes G H u ≤ 3 := by
  by_contra! hc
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
  have hU4 : U.card = 4 := hCount
  have hu8 : spokes G H u ≠ 8 := by
    intro h
    have hh := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hu h
    omega
  have hk : k ≤ 2 * m := by
    have hSub : J ∩ U ⊆ J \ A := fun x hx => by
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      obtain ⟨hxH,hx8⟩ := mem_filter.mp hxU
      exact mem_sdiff.mpr ⟨hxJ,fun h => hInactive x hxH hx8 (mem_filter.mp h).2⟩
    exact (card_le_card hSub).trans hGain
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
      f + r + δ ≤ 5 * J.card + 22 + 2 * k := by
    have hh := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hJ hu hu8 huJ hf
    change f + U.card + r + δ + _ ≤ 5 * J.card + 26 + 2 * k at hh
    rw [hU4] at hh
    omega
  have hRank : J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hh := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hh := hMark 84 hf
    omega
  · obtain ⟨_,_,_,hh⟩ := noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP hCount hJ h
    have hr := hh u hu huJ
    change r = 0 at hr
    omega

#print axioms noP_four_inactive_grade_eleven_spokes_le_three
end Erdos151.Order67.ThirteenHighThirteen
