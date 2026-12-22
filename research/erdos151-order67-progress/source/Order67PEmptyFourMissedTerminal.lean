import Order67PEmptyFourWidthSixImpossible
import Order67PEmptyFourRawBudget
import Order67PEmptyFourTenSevenTerminal

/-! Local terminal profiles for missed-high cones in the four-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_four_missed_high_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      ((J.card = 11 ∧ (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 ∧
        (if Bare G u v then 79 else 78) ≤ (∑ x ∈ J, bareDegree G x) ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 2 ≤ 2 * (J ∩ U).card) ∨
      (J.card = 12 ∧ 6 ≤ (J ∩ H).card ∧ (J ∩ H).card ≤ 7 ∧
        bareContacts G (J \ H) u = 5 ∧ (J ∩ U).card = 3 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0)) := by
  intro U
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn10,hn13,ht,hr⟩ :=
    noP_eight_spoke_cone_terminal_of_misses hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 hv hMiss
  let S := J ∩ H
  let r := bareContacts G (J \ H) u
  let k := (J ∩ U).card
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hU4 : U.card = 4 := hCount
  have hk3 : k ≤ 3 := by
    have hSub : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩),hU4] at hh
    exact hh
  have hRef := noP_four_triple_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hCount
  change 3 * B + 3 * k ≤ 15 * J.card + 15 * S.card + 2 * δ at hRef
  obtain ⟨hSoft,hHard⟩ := noP_raw_upper_from_grade_bounds (J := J) hG hNo14 hH hLow hSpokes hAlpha hP
  change B + k ≤ 5 * J.card + 5 * S.card + δ at hSoft
  change B + 3 * k ≤ 5 * J.card + 7 * S.card at hHard
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ B at hCenter
  have hMono : r ≤ bareContacts G J u := card_le_card (filter_subset_filter _ sdiff_subset)
  have hMarked (f : ℕ) (hf : f ≤ effective G J) : f + 4 + r + δ +
      bareRemainingExcess G H J u + (∑ y ∈ (H \ J).erase u,
        (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 5 * J.card + 27 + 2 * k := by
    have hb := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ hu huJ hf
    simp only [hu8,if_true] at hb
    change f + U.card + r + δ + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * J.card + 27 + 2 * k at hb
    rw [hU4] at hb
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
    refine Or.inl ⟨h,ht5,hr6,?_,?_⟩
    · change (if Bare G u v then 79 else 78) ≤ B
      by_cases huv : Bare G u v
      · have hb : 74 + (r - 1) ≤ B :=
          cone_terminal_raw_ge_floor_add_retained hJ huJ (mem_inter.mpr ⟨hvJ,hv⟩) huv hf
        rw [if_pos huv]
        omega
      · rw [if_neg huv]
        omega
    · change δ + 2 ≤ 2 * k
      omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hh := hMarked 84 hf
    have ht6 : 6 ≤ S.card := by omega
    have ht7 : S.card ≤ 7 := by omega
    have hr5 : r = 5 := by omega
    have hk : k = 3 := by omega
    refine Or.inr ⟨h,ht6,ht7,hr5,hk,?_⟩
    change δ + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0
    omega
  · have hMax := noP_few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
      (by omega : U.card ≤ 5) hJ h hu huJ
    change r ≤ 1 at hMax
    omega

#print axioms noP_four_missed_high_terminal
open Classical in
theorem noP_four_missed_high_exact_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ x ∈ (lows H).filter (Bare G u), ¬ G.Adj v x) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      ((J.card = 11 ∧ (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 ∧
        (if Bare G u v then 79 else 78) ≤ (∑ x ∈ J, bareDegree G x) ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 2 ≤ 2 * (J ∩ U).card) ∨
      (J.card = 12 ∧ (J ∩ H).card = 7 ∧
        bareContacts G (J \ H) u = 5 ∧ (J ∩ U).card = 3 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0)) := by
  intro U
  obtain ⟨J,hJ,hLoc,hvJ,huJ,h⟩ :=
    noP_four_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv hMiss
  refine ⟨J,hJ,hLoc,hvJ,huJ,?_⟩
  rcases h with h | ⟨hn,ht6,ht7,hr,hk,hD⟩
  · exact Or.inl h
  · change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0 at hD
    have hd : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 := by omega
    have hS : (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
      (if y ∈ U then 1 else 0))) = 0 := by omega
    have ht : (J ∩ H).card = 7 := by
      by_contra he
      exact noP_four_width_six_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8
        hJ huJ hn hLoc (by omega) hr.ge hd hk hS
    exact Or.inr ⟨hn,ht,hr,hk,hD⟩

#print axioms noP_four_missed_high_exact_terminal
end Erdos151.Order67.ThirteenHighThirteen
