import Order67ThirteenHighTwelveLocalEndpointBudget

/-! Isolated marks force strong rank-twelve high-grade restrictions. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_independent)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_isolated_high_grade_restriction
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    {p : Fin 67} (hpH : p ∈ H) (hp11 : 11 ≤ bareDegree G p) :
    (bareDegree G p = 12 → (H.filter (fun y => spokes G H y = 8)).card = 0) ∧
      (H.filter (fun y => spokes G H y = 8)).card ≤ 3 := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G p
  have hp12 : bareDegree G p ≤ 12 := (bare_degree_le_independence_number G p).trans hAlpha.le
  have hp8 : spokes G H p ≠ 8 := by
    intro hp8
    have hh := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hpH
    omega
  have hpU : p ∉ U := fun h => hp8 (mem_filter.mp h).2
  have hUH : U ⊆ H := filter_subset _ _
  have hpX : p ∈ H \ U := mem_sdiff.mpr ⟨hpH,hpU⟩
  have hNoMark (x : Fin 67) (hx : x ∈ U) : ¬ Bare G p x := by
    intro hpx
    have hxH := (mem_filter.mp hx).1
    have hx8 := (mem_filter.mp hx).2
    have hZero := hIso x hxH hx8
    have hpMem : p ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hpH,⟨hpx.1.symm,fun ⟨t,hxt,hpt⟩ => hpx.2 ⟨t,hpt,hxt⟩⟩⟩
    have hPos : 0 < bareContacts G H x := card_pos.mpr ⟨p,hpMem⟩
    omega
  have hA0 : A ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hNoMark x (mem_inter.mp hx).2 (mem_filter.mp (mem_inter.mp hx).1).2
  have hHighSub : H.filter (Bare G p) ⊆ (H \ U).erase p := by
    intro x hx
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hpx.1.ne.symm,mem_sdiff.mpr ⟨hxH,fun hxU => hNoMark x hxU hpx⟩⟩
  have hHigh := card_le_card hHighSub
  rw [card_erase_of_mem hpX,card_sdiff_of_subset hUH,hH] at hHigh
  change bareContacts G H p ≤ 13 - U.card - 1 at hHigh
  have hPos : 0 < (H \ U).card := card_pos.mpr ⟨p,hpX⟩
  rw [card_sdiff_of_subset hUH,hH] at hPos
  have hCut := (bare_row_cut (G := G) (H := H) p).1
  have hCutEq := (bare_row_cut (G := G) (H := H) p).2
  have hGradeBudget : bareDegree G p + U.card ≤ 12 + spokes G H p := by omega
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent p)
  have hGrow := enlargement_chain_high_count (H := U) e.chain.toEnlargementChain
  rw [hA0,card_empty] at hGrow
  have hK : e.markCount ≤ 2 * e.steps := by
    change (e.J ∩ U).card ≤ 2 * e.steps
    omega
  obtain ⟨hSize,hWidth,hRet,hContacts⟩ := e.bare_row_bounds
  have hMax := e.independent.card_le_indepNum
  have hStep : e.steps ≤ 1 := by omega
  have hpJ : p ∉ e.J := by
    intro hpJ
    have hpPos : 0 < e.totalContacts p := by omega
    obtain ⟨t,ht⟩ := card_pos.mp hpPos
    have hpt := (mem_filter.mp ht).2
    exact e.independent hpJ (mem_filter.mp ht).1 hpt.1.ne hpt.1
  have hFloor := e.floor_cases (by omega) hAlpha
  have hBudget := e.isolated_budget ctx hH hIso hpH hpJ
  rw [if_neg hp8] at hBudget
  change e.floor + 2 * U.card + e.retainedLow p + e.deficit + e.lowExcess ≤
    5 * e.J.card + 26 + 3 * e.markCount at hBudget
  change (bareDegree G p = 12 → U.card = 0) ∧ U.card ≤ 3
  rcases hFloor with h9 | h10 | h11 | h12 <;> omega

#print axioms gen03_isolated_high_grade_restriction
end Erdos151.Order67.LocalEndpoint
