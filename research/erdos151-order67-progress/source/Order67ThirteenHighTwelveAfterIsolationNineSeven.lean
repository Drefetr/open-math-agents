import Order67ThirteenHighTwelveLocalEndpointBudget
import Order67ThirteenHighTwelveAfterIsolationGradeSums

/-! The actual (9,7) terminal for the two- and three-mark cases. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint exists_endpoint)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent omitted_of_positive_low_contacts)
open scoped Classical

theorem nine_seven_endpoint
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hCount : (H.filter fun u => spokes G H u = 8).card = 2 ∨
      (H.filter fun u => spokes G H u = 8).card = 3)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTop : ∀ u ∈ H, bareDegree G u ≤ 10) (hTen : (H.filter fun u => bareDegree G u = 10).card ≤ 2)
    (hxH : x ∈ H) (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ bareRow G x ∩ H ⊆ e.J ∧
      ((e.J.card = 11 ∧ e.width = 6 ∧ 1 ≤ e.markCount ∧
        e.markCount ≤ ((e.J ∩ H).filter fun u => bareDegree G u = 10).card) ∨
      (e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = e.marks.card ∧
        e.deficit + 2 + e.lowExcess ≤ e.marks.card)) := by
  obtain ⟨e⟩ := exists_endpoint (H := H) (bare_row_independent (G := G) x)
  obtain ⟨hSize,hWidth,hRet,hCross⟩ := e.bare_row_bounds
  have hOrder := e.independent.card_le_indepNum.trans_eq hAlpha
  have hFloor := e.floor_cases (by omega) hAlpha
  have hxJ := omitted_of_positive_low_contacts e.independent
    (show 0 < bareContacts G (e.J \ H) x by change 0 < e.retainedLow x; omega)
  have hMark (u : Fin 67) (hu : u ∈ H) (hc : spokes G H u = 8) : bareDegree G u = 8 := by
    obtain ⟨hRow,hEq⟩ := bare_row_cut (G := G) (H := H) u
    rw [hEq,hIso u hu hc,hc] at hRow
    omega
  obtain ⟨hRawUp,hDef⟩ := e.raw_with_grade_ten_count ctx hMark hTop hGrade
  let t := ((e.J ∩ H).filter fun u => bareDegree G u = 10).card
  change e.raw + e.markCount ≤ 5 * e.J.card + 4 * e.width + t at hRawUp
  change t ≤ e.deficit at hDef
  have ht : t ≤ 2 := (card_le_card (filter_subset_filter _ inter_subset_right)).trans hTen
  have hm : e.marks.card = 2 ∨ e.marks.card = 3 := hCount
  have hk : e.markCount ≤ e.marks.card := card_le_card inter_subset_right
  have hRaw := e.raw_root_floor ctx hxH hxJ
  have hBud := e.isolated_budget ctx hH hIso hxH hxJ
  rw [hx7,if_neg (by decide : (7 : ℕ) ≠ 8)] at hBud
  have hCases : (e.J.card = 11 ∧ e.width = 6 ∧ 1 ≤ e.markCount ∧ e.markCount ≤ t) ∨
      (e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = e.marks.card ∧
        e.deficit + 2 + e.lowExcess ≤ e.marks.card) := by
    rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega
  have hKeep : bareRow G x ∩ H ⊆ e.J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    rcases hCases with h | h <;> omega
  exact ⟨e,hxJ,hKeep,hCases⟩

#print axioms nine_seven_endpoint
end Erdos151.Order67.AfterIsolation
