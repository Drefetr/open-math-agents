import Order67PEmptyEightGradeCaps
import Order67PEmptyRawGradeBudget

/-! Exact terminals of the eight-spoke cone when the spoke class has size eight. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_eight_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
        2 * (J ∩ U).card := by
  let U := H.filter fun y => spokes G H y = 8
  have hU8 : U.card = 8 := hCount
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_eight_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn10,hn13,ht,hr⟩ :=
    noP_eight_spoke_cone_terminal_of_misses hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 hv hMiss
  let k := (J ∩ U).card
  let t := (J ∩ H).card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
  let E := bareRemainingExcess G H J u
  let D := ∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))
  let B := ∑ x ∈ J, bareDegree G x
  change t + 17 ≤ 2 * J.card at ht
  change 17 ≤ J.card + r at hr
  have hk : k ≤ t := card_le_card (fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩)
  have hk7 : k ≤ 7 := by
    have hs : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hLe := card_le_card hs
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩ : u ∈ U),hU8] at hLe
    exact hLe
  have hRaw := noP_double_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * t + δ at hRaw
  have hCenter := effective_add_center_excess_le_raw (H := H) hJ huJ
  change effective G J + (r - 2) ≤ B at hCenter
  have hMark (f : ℕ) (hf : f ≤ effective G J) :
      f + 8 + r + δ + E + D ≤ 5 * J.card + 27 + 2 * k := by
    have hm := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hu huJ hf
    rw [if_pos hu8] at hm
    change f + U.card + r + δ + E + D ≤ 5 * J.card + 27 + 2 * k at hm
    omega
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with hn | hn | hn | hn
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal hn
    have := hMark 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal hn
    have := hMark 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hn
    have hm := hMark 84 hf
    have hPart := card_sdiff_add_card_inter J H
    change (J \ H).card + t = J.card at hPart
    have hrLe : r ≤ (J \ H).card := card_filter_le _ _
    exact ⟨J,hJ,hLocal,hvJ,huJ,hn,by omega,by omega,by change δ + E + D + 10 ≤ 2*k; omega⟩
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ hn
    have := hMark 95 hf
    omega

#print axioms noP_eight_missed_high_terminal

end Erdos151.Order67.ThirteenHighThirteen
