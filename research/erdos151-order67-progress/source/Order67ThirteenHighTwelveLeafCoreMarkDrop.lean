import Order67ThirteenHighTwelveLeafCorePureLeaf
import Order67ThirteenHighTwelvePhysicalMarkDrop
import Order67ThirteenHighTwelveNoEightTenNeighborClique

/-! On the two-leaf face a discarded marked spoke must touch two marks and a third high. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open RankElevenLowIncidence (highMask retained)
open scoped Classical

theorem leaf_core_forces_markdrop {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hm : (H.filter (fun z => spokes G H z = 8)).card = 3) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hWidth : ∀ J : Finset (Fin 67), G.IsIndepSet J →
      ((J ∩ H) \ (H.filter (fun z => spokes G H z = 8))).card ≤ 5 ∧
      ((J ∩ H).filter (fun z => bareDegree G z=9)).card ≤ 4)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 →
      (bareContacts G H z = 1 ∨ bareContacts G H z = 2 ∧ bareDegree G z = 9))
    {x : Fin 67} (hx : x ∈ H) (hx8 : spokes G H x = 8) :
    let M := H.filter (fun z => spokes G H z = 8)
    ∃ l ∈ lows H, x ∈ highMask G H l ∧ 2 ≤ (highMask G H l ∩ M).card ∧ 3 ≤ (highMask G H l).card := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  obtain ⟨hU,hN⟩ := hWidth e.J e.independent
  obtain ⟨hxJ,_,hw,hr,hZero,_,hk,hSel⟩ :=
    leaf_core_mark_terminal ctx hH ha hHigh h hm hCap hx hx8 e hU hN
  obtain ⟨u,hu⟩ := card_pos.mp hk
  have huJ := (mem_inter.mp hu).1
  have huM := (mem_inter.mp hu).2
  apply RankTwelveMask.physical_markdrop h e hx hx8 hxJ (P := e.J ∩ H) Subset.rfl
    (mem_inter.mpr ⟨huJ,(mem_filter.mp huM).1⟩) (mem_filter.mp huM).2 _ hZero (r := 5) _ _
  · intro y hy t ht hyt
    have hyH := (mem_inter.mp hy).2
    by_cases hy8 : spokes G H y = 8
    · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH ha hP hy8 ht hyt
    have hs := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
    have hb := hCap y hyH
    have hsl := hSel y hy
    have hsp := ctx.spokesCap y hyH
    rcases hRows y hyH hy8 with hd | ⟨hd,h9⟩
    · exact leaf_core_eight_seven_low_pure ctx ha hCap (fun J hJ => (hWidth J hJ).2.trans (by decide))
        hyH (by omega) (by omega) t ht hyt
    · exact three_marks_max_nine_nine_seven_pure ctx hH ha h hm hCap hyH h9 (by omega) t hyt
  · exact hr.ge
  · exact hw

#print axioms leaf_core_forces_markdrop
end Erdos151.Order67.AfterIsolation
