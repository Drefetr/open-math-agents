import Order67ThirteenHighTwelveLocalEndpointBudget

/-! Four marks exclude an inactive (11,5) high via its actual bare-row endpoint. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs bare_row_independent)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_four_marks_no_inactive_eleven_five
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {p : Fin 67} (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp5 : spokes G H p = 5)
    (hInactive : bareContacts G (H.filter (fun y => spokes G H y = 8)) p = 0) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G p
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent p)
  have hU : U.card = 4 := hm
  have hA0 : A ∩ U = ∅ := by
    apply card_eq_zero.mp
    have he : A ∩ U = U.filter (Bare G p) := by ext x; simp [A,bareRow,and_comm]
    rw [he]
    exact hInactive
  have hGrow := enlargement_chain_high_count (H := U) e.chain.toEnlargementChain
  rw [hA0,card_empty] at hGrow
  have hK : e.markCount ≤ 2 * e.steps := by
    change (e.J ∩ U).card ≤ 2 * e.steps
    omega
  obtain ⟨hSize,hWidth,hRet,hContacts⟩ := e.bare_row_bounds
  rw [hp11] at hSize
  rw [hp5] at hRet
  have hMax := e.independent.card_le_indepNum
  have hStep : e.steps ≤ 1 := by omega
  have hpJ : p ∉ e.J := by
    intro hpJ
    have hpPos : 0 < e.totalContacts p := by omega
    obtain ⟨t,ht⟩ := card_pos.mp hpPos
    have hpt := (mem_filter.mp ht).2
    exact e.independent hpJ (mem_filter.mp ht).1 hpt.1.ne hpt.1
  have hFloor := e.floor_cases (by omega) hAlpha
  have hBudget := e.marked_budget ctx hH hAlpha hP hpH hpJ
  rw [if_neg (by omega : spokes G H p ≠ 8)] at hBudget
  change e.floor + U.card + e.retainedLow p + e.deficit + e.lowExcess ≤
    5 * e.J.card + 26 + 2 * e.markCount at hBudget
  rcases hFloor with h9 | h10 | h11 | h12 <;> omega

#print axioms gen03_four_marks_no_inactive_eleven_five
end Erdos151.Order67.LocalEndpoint
