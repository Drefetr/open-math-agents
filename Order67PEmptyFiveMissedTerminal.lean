import Order67PEmptyFiveElevenSix
import Order67PEmptyRawGradeBudget

/-! Five-hub missed-high cones have only the exact eleven and twelve terminal shapes. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_five_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      ((J.card = 11 ∧ (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 ∧
        (∑ x ∈ J, bareDegree G x) = 78 ∧ ¬ Bare G u v) ∨
      (J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧ (J ∩ U).card = 4 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 1)) := by
  intro U
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn10,hn13,ht,hr⟩ :=
    noP_eight_spoke_cone_terminal_of_misses hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 hv hMiss
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hU5 : U.card = 5 := hCount
  have hk4 : k ≤ 4 := by
    have hSub : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩),hU5] at hh
    exact hh
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 11 := by
    have h12 := noP_five_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
    have h13 := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hx
    have hBound := (bare_degree_le_independence_number G x).trans_eq hAlpha
    omega
  have hNear (x : Fin 67) (hx : x ∈ H) (hx6 : 6 ≤ spokes G H x) : bareDegree G x ≤ 10 := by
    have h11 := hGrade x hx
    by_contra! hn
    have hb11 : bareDegree G x = 11 := by omega
    have h17 := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hx
    have he : spokes G H x = 6 := by omega
    exact noP_five_no_eleven_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hx he hb11
  have hRaw := noP_double_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * S.card + δ at hRaw
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hMono : r ≤ bareContacts G J u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hMarked (f : ℕ) (hf : f ≤ effective G J) : f + 5 + r + δ +
      bareRemainingExcess G H J u + (∑ y ∈ (H \ J).erase u,
        (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 5 * J.card + 27 + 2 * k := by
    have hb := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ hu huJ hf
    simp only [hu8,if_true] at hb
    change f + U.card + r + δ + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * J.card + 27 + 2 * k at hb
    rw [hU5] at hb
    exact hb
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRC : r ≤ (J \ H).card := card_filter_le _ _
  change S.card + 17 ≤ 2 * J.card at ht
  change 17 ≤ J.card + r at hr
  refine ⟨J,hJ,hLocal,hvJ,huJ,?_⟩
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hh := hMarked 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hh := hMarked 74 hf
    have ht5 : S.card = 5 := by omega
    have hr6 : r = 6 := by omega
    have hB : B = 78 := by omega
    refine Or.inl ⟨h,ht5,hr6,hB,?_⟩
    intro huv
    have hb : 74 + (r - 1) ≤ B :=
      cone_terminal_raw_ge_floor_add_retained hJ huJ (mem_inter.mpr ⟨hvJ,hv⟩) huv hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hh := hMarked 84 hf
    have ht7 : S.card = 7 := by omega
    have hr5 : r = 5 := by omega
    have hk : k = 4 := by omega
    refine Or.inr ⟨h,ht7,hr5,hk,?_⟩
    change δ + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 1
    omega
  · have hMax := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      hCount.le hJ h hu huJ
    change r ≤ 1 at hMax
    omega

#print axioms noP_five_missed_high_terminal
end Erdos151.Order67.ThirteenHighThirteen
