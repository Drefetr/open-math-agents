import Order67PEmptyFourNoMixedTenSeven

/-! Marked bound at a nonhub with no bare mixed edge. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_four_no_mixed_marked_nonhub_budget
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 →
      ∀ v ∈ H, spokes G H v ≠ 8 → ¬ Bare G u v)
    (hJ : G.IsIndepSet J) (huH : u ∈ H) (hu8 : spokes G H u ≠ 8) (huJ : u ∉ J) :
    let U := H.filter fun y => spokes G H y = 8
    let k := (J ∩ U).card
    effective G J + bareContacts G (J \ H) u + (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤
      5 * J.card + 18 + 3 * k + min k (4 - k) := by
  intro U k
  let S := J ∩ H
  let T := J ∩ U
  let Y := U \ J
  let W := (H \ J).erase u
  let d := ∑ x ∈ S, (7 - spokes G H x)
  let r := bareContacts G (J \ H) u
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hU4 : U.card = 4 := hCount
  have hYcard : Y.card + k = 4 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hh
    change Y.card + k = U.card at hh
    omega
  have hyW : Y ⊆ W := fun y hy => by
    obtain ⟨hyU,hyJ⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
    exact mem_erase.mpr ⟨fun h => hu8 (h ▸ hy8),mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
  have hCap (y : Fin 67) (hy : y ∈ U) : bareContacts G H y ≤ 1 :=
    noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes hAlpha hP
      (mem_filter.mp hy).1 (mem_filter.mp hy).2
  have hEach (y : Fin 67) (hy : y ∈ Y) : bareContacts G T y + q y = 1 := by
    have hyU := (mem_sdiff.mp hy).1
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
    have hEq : S.filter (Bare G y) = T.filter (Bare G y) := by
      apply Subset.antisymm _ (filter_subset_filter _ (inter_subset_inter Subset.rfl (filter_subset _ _)))
      intro x hx
      obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
      have hxU : x ∈ U := by
        by_contra hxU
        exact hNoMixed y hyH hy8 x hxH (fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)) hyx
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,hxU⟩,hyx⟩
    have hE : bareContacts G S y = bareContacts G T y := congrArg card hEq
    have hSub : bareContacts G S y ≤ bareContacts G H y :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have h1 := hCap y hyU
    dsimp only [q]
    rw [if_pos hyU]
    omega
  have hY := sum_congr (s₁ := Y) rfl hEach
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hY
  have hCrossK : (∑ y ∈ Y, bareContacts G T y) ≤ k := by
    rw [sum_bareContacts_comm]
    have hh := sum_le_sum (s := T) (g := fun _ => 1) fun x hx =>
      (card_le_card (filter_subset_filter (Bare G x)
        (sdiff_subset.trans (filter_subset _ _) : Y ⊆ H))).trans (hCap x (mem_inter.mp hx).2)
    rw [sum_const,smul_eq_mul,mul_one] at hh
    exact hh
  have hCrossY : (∑ y ∈ Y, bareContacts G T y) ≤ 4 - k := by omega
  have hCross := le_min hCrossK hCrossY
  have hShort := sum_le_sum_of_subset_of_nonneg (f := q) hyW (fun _ _ _ => Nat.zero_le _)
  have hM := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ huH huJ
    (le_refl (effective G J))
  change effective G J + U.card + r + d + bareRemainingExcess G H J u + (∑ y ∈ W, q y) ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hM
  rw [hU4,if_neg hu8] at hM
  change effective G J + r + d ≤ 5 * J.card + 18 + 3 * k + min k (4 - k)
  omega

#print axioms noP_four_no_mixed_marked_nonhub_budget
end Erdos151.Order67.ThirteenHighThirteen