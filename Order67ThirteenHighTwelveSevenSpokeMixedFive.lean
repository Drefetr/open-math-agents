import Order67ThirteenHighTwelveSevenSpokeCapSaturation
import Order67ThirteenHighTwelveSevenSpokeNoExtension
import Order67ThirteenHighTwelveSevenSpokeCrossing

/-! The actual terminal crossing when all five marks are selected. -/
namespace Erdos151.Order67.SevenSpokes

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs bare_row_card)
open ManyHigh (bareRow bare_row_cut)
open LocalEndpoint
open LocalEndpoint.Endpoint
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem deficit_zero_of_no_eleven_six (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hNoEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 6)
    (e : Endpoint G H I) (hExact : e.raw + e.markCount = 5 * e.J.card + 5 * e.width + e.deficit) :
    e.deficit = 0 := by
  have hs := endpoint_cap_saturation ctx hH hAlpha hP e hExact
  unfold Endpoint.deficit
  apply sum_eq_zero
  intro x hx
  have hxH := (mem_inter.mp hx).2
  by_cases hc : 7 ≤ spokes G H x
  · exact Nat.sub_eq_zero_of_le hc
  · have hNot8 : spokes G H x ≠ 8 := by omega
    have he : bareDegree G x = 10 + (7 - spokes G H x) := by simpa [hNot8] using hs x hx
    have hb := (bare_degree_le_independence_number G x).trans_eq hAlpha
    by_cases h6 : spokes G H x = 6
    · exact (hNoEleven x hxH (by omega) h6).elim
    · have h5 : spokes G H x = 5 := by omega
      have h12 : bareDegree G x = 12 := by omega
      have h4 := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hxH h12
      omega

private theorem endpoint_hard_mark_cap (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (e : Endpoint G H I) : e.raw + 3 * e.markCount ≤ 5 * e.J.card + 7 * e.width := by
  let S := e.J ∩ H
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x + (if x ∈ e.marks then 3 else 0) ≤ 12 := by
    by_cases hxM : x ∈ e.marks
    · have hx8 : spokes G H x = 8 := (mem_filter.mp hxM).2
      have hb := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP (mem_inter.mp hx).2
      simp [hx8] at hb
      simp [hxM]
      omega
    · simpa [hxM] using (bare_degree_le_independence_number G x).trans_eq hAlpha
  have hFilter : S.filter (fun x => x ∈ e.marks) = e.J ∩ e.marks := by
    ext x
    simp [S,Endpoint.marks,and_assoc,and_left_comm,and_comm]
  have hCount : (∑ x ∈ S, if x ∈ e.marks then (3 : ℕ) else 0) = e.markCount * 3 := by
    rw [← sum_filter,hFilter,sum_const,smul_eq_mul]
    rfl
  have hh := sum_le_sum hEach
  rw [sum_add_distrib,hCount,sum_const,smul_eq_mul] at hh
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5 * (e.J \ H).card + ∑ x ∈ S, bareDegree G x at hRaw
  have hCard := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + S.card = e.J.card at hCard
  change e.raw + 3 * e.markCount ≤ 5 * e.J.card + 7 * S.card
  omega

theorem mixed_five_marked_companion (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hNoEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 6)
    {u : Fin 67} (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu8 : spokes G H u = 8)
    (f : Endpoint G H (bareRow G u)) (hm : f.marks.card = 5) :
    bareRow G u ∩ H ⊆ f.J ∧ 2 + f.lowExcess < f.markCount := by
  obtain ⟨hSize,hWidth,hRet,hTotal⟩ := f.bare_row_bounds
  rw [hu9] at hSize hWidth hTotal
  rw [hu8] at hWidth hRet
  have hHi := f.independent.card_le_indepNum.trans_eq hAlpha
  have huO : u ∉ f.J := by
    intro huJ
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < f.totalContacts u by omega)
    obtain ⟨hvJ,huv⟩ := mem_filter.mp hv
    exact f.independent huJ hvJ huv.1.ne huv.1
  have hk : f.markCount ≤ 4 := by
    have huM : u ∈ f.marks := mem_filter.mpr ⟨huH,hu8⟩
    have hC := card_sdiff_add_card_inter f.marks f.J
    rw [inter_comm] at hC
    change (f.marks \ f.J).card + f.markCount = f.marks.card at hC
    have hPos := card_pos.mpr ⟨u,mem_sdiff.mpr ⟨huM,huO⟩⟩
    omega
  have hFloor := f.floor_cases (by omega : 9 ≤ f.J.card) hAlpha
  have hRaw := f.raw_root_floor ctx huH huO
  have hCap := endpoint_raw_plus_marks_cap ctx hH hAlpha hP f
  let eta := 5 * f.J.card + 5 * f.width + f.deficit - (f.raw + f.markCount)
  have hEq : f.raw + f.markCount + eta = 5 * f.J.card + 5 * f.width + f.deficit := by dsimp [eta]; omega
  have hBudget := f.marked_budget ctx hH hAlpha hP huH huO
  rw [hm,if_pos hu8] at hBudget
  have hout := mixed_five (lam := f.lowExcess) hFloor (by omega) hk (by omega) hEq
    (endpoint_hard_mark_cap ctx hH hAlpha hP f)
    (by omega) (fun hEta => deficit_zero_of_no_eleven_six ctx hH hAlpha hP hNoEleven f (by omega))
  have hLost : ((bareRow G u ∩ H) \ f.J).card = 0 := by omega
  exact ⟨sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost),hout.2⟩

#print axioms mixed_five_marked_companion

theorem ten_seven_no_full_five_mark_endpoint (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (hNoEleven : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 6)
    {x u : Fin 67} (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx7 : spokes G H x = 7)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hux : Bare G u x)
    (e : Endpoint G H (bareRow G x)) (he12 : e.J.card = 12) (heWidth : e.width = 7)
    (hm : e.marks.card = 5) (hk : e.markCount = 5) : False := by
  have hU := (bare_row_cut (G := G) (H := H) u).1
  have hxU : x ∈ bareRow G u ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hux⟩,hxH⟩
  have hPos := card_pos.mpr ⟨x,hxU⟩
  have hCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP huH
  rw [hu8] at hCap
  have hu9 : bareDegree G u = 9 := by omega
  let f : Endpoint G H (bareRow G u) := Classical.choice (exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent u))
  have hfM : f.marks.card = 5 := hm
  obtain ⟨hfOld,hfStrict⟩ := mixed_five_marked_companion ctx hH hAlpha hP hNoEleven huH hu9 hu8 f hfM
  have hxF : x ∈ f.J := hfOld hxU
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hc3 : (bareRow G x ∩ H).card = 3 := by omega
  have hBounds := e.bare_row_bounds
  have hSteps : e.steps = 2 := by omega
  have hGrowth := e.high_growth
  have hLost : ((bareRow G x ∩ H) \ e.J).card = 0 := by omega
  have hOld : bareRow G x ∩ H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hxJ : x ∉ e.J := by
    intro h
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (bareRow G x ∩ H).card by omega)
    have hb : Bare G x y := (mem_filter.mp (mem_inter.mp hy).1).2
    exact e.independent h (hOld hy) hb.1.ne hb.1
  let D := ((lows H).filter (Bare G x)) \ e.J
  have hDL : D ⊆ (bareRow G x) \ e.J := by
    intro y hy
    obtain ⟨hyLow,hyJ⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hyLow).2⟩,hyJ⟩
  have hD2 := (card_le_card hDL).trans (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
  rw [hSteps] at hD2
  have hDout : D ⊆ lows H \ f.J := by
    intro y hy
    have hM := mem_filter.mp (mem_sdiff.mp hy).1
    refine mem_sdiff.mpr ⟨hM.1,fun hyJ => f.independent hxF hyJ hM.2.1.ne hM.2.1⟩
  have hDsum := sum_le_sum_of_subset_of_nonneg (f := fun y => bareContacts G f.J y - 2)
    hDout (fun _ _ _ => Nat.zero_le _)
  change (∑ y ∈ D, (bareContacts G f.J y - 2)) ≤ f.lowExcess at hDsum
  have hNo := no_independent_extension_of_ten_seven_row ctx hH hAlpha hP hxH hx10 hx7
  have hCross := common_mark_capacity ctx hH hAlpha hP e.independent f.independent hxF hxJ hOld hNo
  change e.markCount + f.markCount ≤ e.marks.card + D.card + ∑ y ∈ D, (bareContacts G f.J y - 2) at hCross
  omega

#print axioms ten_seven_no_full_five_mark_endpoint
end Erdos151.Order67.SevenSpokes
