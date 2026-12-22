import Order67ThirteenHighTwelveNoPEightMixedBareExists
import Order67ThirteenHighTwelveNoPMixedHighPartition

/-! Without an isolated eight-spoke high, every eight-spoke high has one pure high edge. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_eight_regular_of_no_isolate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hI0 : (noPEightIsolates G H).card = 0)
    (hxH : x ∈ H) (hx8 : spokes G H x = 8) :
    bareDegree G x = 9 ∧ PureAt G x ∧ ∃ y ∈ H, H.filter (Bare G x) = {y} ∧ Bare G x y := by
  have hPos : 0 < bareContacts G H x := by
    by_contra hn
    have h : x ∈ noPEightIsolates G H := mem_filter.mpr ⟨mem_filter.mpr ⟨hxH,hx8⟩,by omega⟩
    exact (Nat.ne_of_gt (card_pos.mpr ⟨x,h⟩)) hI0
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (H.filter (Bare G x)).card from hPos)
  obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
  have hRow := no_p_eight_spoke_high_row_of_bare_mate ctx hH hAlpha hP hxH hx8 hyH hxy
  have hC : bareContacts G H x = 1 := by
    change (H.filter (Bare G x)).card = 1
    rw [hRow,card_singleton]
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
  refine ⟨by omega,?_,y,hyH,hRow,hxy⟩
  intro t hxt
  by_cases ht : t ∈ H
  · have he := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hxH hx8 hyH ht hxy hxt
    exact he ▸ hxy
  · exact rank_twelve_no_eight_ten_eight_spoke_low_purity ctx hH hAlpha hP hx8 ht hxt

#print axioms rank_twelve_no_p_eight_regular_of_no_isolate
end Erdos151.Order67
