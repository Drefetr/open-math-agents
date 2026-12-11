import Order67ThirteenHighTwelveNoPEightMixedCenterBudget
import Order67PEmptyMixedSpillHighCap
import Order67PEmptyEightFourStarIncidence

/-! A six-mark terminal may spend one unit of excess away from its root. -/
namespace Erdos151.Order67.EightMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}

open Classical in
theorem six_selected_grade_bound (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6) :
    ∀ x ∈ (K.anchors ∩ H).erase p, bareDegree G x ≤ 9 := by
  intro x hx
  obtain ⟨hxp,hxS⟩ := mem_erase.mp hx
  obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
  have hx8 : spokes G H x = 8 := by
    by_contra h
    have ht := K.six_exterior_single hH h8 huH hu8 hpH hp8 hSix
    have hxT : x ∈ K.anchors ∩ (H \ H.filter (fun x => spokes G H x = 8)) :=
      mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,fun hx => h (mem_filter.mp hx).2⟩⟩
    exact hxp (mem_singleton.mp (ht ▸ hxT))
  have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxH
  omega

open Classical in
theorem six_raw_upper (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6) :
    (∑ x ∈ K.anchors, bareDegree G x) ≤ 89 := by
  let J := K.anchors
  let S := J ∩ H
  have hpS : p ∈ S := mem_inter.mpr ⟨K.center_selected,hpH⟩
  have hs7 : S.card = 7 := K.width
  have hLow := (card_sdiff_add_card_inter J H).trans K.card
  change (J \ H).card + S.card = 12 at hLow
  have hSmall := sum_le_sum (g := fun _ => 9) (K.six_selected_grade_bound ctx hH hAlpha hP h8 huH hu8 hpH hp8 hSix)
  change (∑ x ∈ S.erase p, bareDegree G x) ≤ ∑ _x ∈ S.erase p, (9 : ℕ) at hSmall
  rw [sum_const,smul_eq_mul,card_erase_of_mem hpS,hs7] at hSmall
  have hSum := sum_erase_add S (bareDegree G) hpS
  have hpB := rank_twelve_no_p_eight_mark_grade_le_ten ctx hH hAlpha hP h8 hpH
  have hRaw := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRaw
  change (∑ x ∈ J, bareDegree G x) ≤ 89
  omega

open Classical in
theorem six_offroot_high_excess_no_low (K : EightMixedProbe G H u p) (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8) (hup : Bare G u p)
    (hSix : (K.anchors ∩ H.filter (fun x => spokes G H x = 8)).card = 6)
    {y : Fin 67} (hy : y ∈ (H \ K.anchors).erase u) (hy3 : 3 ≤ bareContacts G (K.anchors ∩ H) y) :
    ∀ l ∉ H, bareContacts G K.anchors l ≤ 2 := by
  have hLocal := ordinary_local_of_maximum_independent K.indep (K.card.trans hAlpha.symm)
  have hRaw := K.six_raw_upper ctx hH hAlpha hP h8 huH hu8 hpH hp8 hSix
  have hRem : bareRemainingExcess G H K.anchors u = 0 := by
    by_contra h
    have hPos : 0 < bareRemainingExcess G H K.anchors u := by omega
    have hCap := ThirteenHighThirteen.mixed_local_twelve_positive_remaining_excess_bounds_high_crossings
      ctx.fourFree ctx.no14 K.indep hLocal K.card K.root_omitted (mem_inter.mpr ⟨K.center_selected,hpH⟩)
      hup K.retained.ge hRaw hPos y hy
    omega
  intro l hlH
  by_cases hlJ : l ∈ K.anchors
  · have hEmpty : K.anchors.filter (Bare G l) = ∅ := filter_eq_empty_iff.mpr
      (fun t ht hlt => K.indep hlJ ht hlt.1.ne hlt.1)
    change (K.anchors.filter (Bare G l)).card ≤ 2
    rw [hEmpty,card_empty]
    decide
  · exact ThirteenHighThirteen.four_star_zero_remaining_excess_bounds_omitted_low hRem huH K.root_omitted hlH hlJ

#print axioms six_selected_grade_bound
#print axioms six_raw_upper
#print axioms six_offroot_high_excess_no_low
end Erdos151.Order67.EightMixedProbe
