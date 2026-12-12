import Order67ThirteenHighTwelveLocalEndpointBudget

/-! A (12,4) high must meet at least three of four marks. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs bare_row_independent)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_four_marks_twelve_four_needs_three
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {p : Fin 67} (hpH : p ∈ H) (hp12 : bareDegree G p = 12) (hp4 : spokes G H p = 4) :
    3 ≤ bareContacts G (H.filter (fun y => spokes G H y = 8)) p := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G p
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent p)
  have hU : U.card = 4 := hm
  obtain ⟨hSize,hWidth,hRet,hContacts⟩ := e.bare_row_bounds
  rw [hp12] at hSize
  rw [hp4] at hRet
  have hMax := e.independent.card_le_indepNum
  have hStep : e.steps = 0 := by omega
  have hJ12 : e.J.card = 12 := by omega
  have hpJ : p ∉ e.J := by
    intro hpJ
    have hpPos : 0 < e.totalContacts p := by omega
    obtain ⟨t,ht⟩ := card_pos.mp hpPos
    have hpt := (mem_filter.mp ht).2
    exact e.independent hpJ (mem_filter.mp ht).1 hpt.1.ne hpt.1
  have hKeep : A ⊆ e.J := by
    have hh := (enlargement_chain_bounds e.chain.toEnlargementChain).2.1
    change (A \ e.J).card ≤ e.steps at hh
    have : (A \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp this)
  have hA12 : A.card = 12 := by change (bareRow G p).card = 12; rw [TwelveHighUpper.bare_row_card,hp12]
  have hAJ : A = e.J := eq_of_subset_of_card_le hKeep (by omega)
  have hK : e.markCount = bareContacts G U p := by
    change (e.J ∩ U).card = (U.filter (Bare G p)).card
    rw [← hAJ]
    have he : A ∩ U = U.filter (Bare G p) := by ext x; simp [A,bareRow,and_comm]
    rw [he]
  have hFloor : e.floor = 84 := by simp [Endpoint.floor,hJ12]
  have hBudget := e.marked_budget ctx hH hAlpha hP hpH hpJ
  rw [if_neg (by omega : spokes G H p ≠ 8),hFloor] at hBudget
  change 84 + U.card + e.retainedLow p + e.deficit + e.lowExcess ≤
    5 * e.J.card + 26 + 2 * e.markCount at hBudget
  change 3 ≤ bareContacts G U p
  omega

#print axioms gen03_four_marks_twelve_four_needs_three
end Erdos151.Order67.LocalEndpoint
