import Order67ThirteenHighTwelveMarkedArithmetic
import Order67ThirteenHighTwelveAfterIsolationRawBound

/-! No (11,5) root exists in the positive isolated-mark range. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs bare_row_independent)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_isolated_no_eleven_five
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : 1 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    {p : Fin 67} (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp5 : spokes G H p = 5) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G p
  have hA0 : A ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxU := (mem_inter.mp hx).2
    have hpx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_filter.mp hxU).1
    have hx8 := (mem_filter.mp hxU).2
    have hZero := hIso x hxH hx8
    have hpMem : p ∈ H.filter (Bare G x) := mem_filter.mpr ⟨hpH,⟨hpx.1.symm,fun ⟨t,hxt,hpt⟩ => hpx.2 ⟨t,hpt,hxt⟩⟩⟩
    have hPos : 0 < bareContacts G H x := card_pos.mpr ⟨p,hpMem⟩
    omega
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) (bare_row_independent p)
  have hGrow := enlargement_chain_high_count (H := U) e.chain.toEnlargementChain
  rw [hA0,card_empty] at hGrow
  have hK : e.markCount ≤ 2 * e.steps := by
    change (e.J ∩ U).card ≤ 2 * e.steps
    omega
  have hk : e.markCount ≤ e.marks.card := card_le_card inter_subset_right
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
  have hFloorCase := e.floor_cases (by omega) hAlpha
  have hn : (e.J.card = 11 ∧ e.floor = 74) ∨ (e.J.card = 12 ∧ e.floor = 84) := by
    rcases hFloorCase with h | h | h | h <;> omega
  have hFloor := e.raw_root_floor ctx hpH hpJ
  have hRaw : e.floor + 20 ≤ e.raw + e.J.card := by omega
  have hBudget := e.isolated_budget ctx hH hIso hpH hpJ
  rw [if_neg (by omega : spokes G H p ≠ 8)] at hBudget
  have hCross : e.floor + 2 * e.marks.card + 16 + e.deficit ≤
      6 * e.J.card + 26 + 3 * e.markCount := by omega
  have hCap := e.gen03_isolated_raw_bound ctx hIso hGrade
  have hWidth' : e.width + 16 ≤ 2 * e.J.card := by
    rw [hp11,hp5] at hWidth
    omega
  have hNew : e.markCount + 22 ≤ 2 * e.J.card := by omega
  exact MarkedArithmetic.no_eleven_five hm hk hNew hn hWidth' hCross hRaw hCap

#print axioms gen03_isolated_no_eleven_five
end Erdos151.Order67.LocalEndpoint
