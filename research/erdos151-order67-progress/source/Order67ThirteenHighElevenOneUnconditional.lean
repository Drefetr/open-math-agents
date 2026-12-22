import Order67ThirteenHighElevenOneLeafFinish
import Order67ThirteenHighElevenOneSmallNearXI
import Order67ThirteenHighElevenOneOrZero

/-! Independence eleven cannot have exactly one eight-spoke high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) : False := by
  apply rank_eleven_one_eight_impossible_of_selected_leaf_xi c hH hAlpha hOne
  intro p s hp hp11 hp2 hNoA hs hs7 hs8 I hI hn ht hr hSelected
  let C := ManyHigh.bareRow G s \ H
  have hCut : (I \ H).filter (Bare G s) = I ∩ C := by
    ext x
    simp only [C,ManyHigh.bareRow,mem_sdiff,mem_filter,mem_inter,mem_univ,true_and]
    tauto
  have hR : 4 ≤ (I ∩ C).card := by
    change 4 ≤ ((I \ H).filter (Bare G s)).card at hr
    rwa [hCut] at hr
  exact rank_eleven_one_eight_small_nearXI_center_or_W_impossible c hH hAlpha hOne
    hp hp11 hp2 hNoA hs hs7 hs8 rfl hI hn hR ht hSelected

open Classical in
theorem rank_eleven_eight_spoke_highs_empty
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    isolates G H = ∅ := by
  have h1 := rank_eleven_eight_spoke_highs_card_le_one c hH hAlpha
  by_contra h
  have hPos := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h)
  exact rank_eleven_one_eight_impossible c hH hAlpha (by omega)

#print axioms rank_eleven_one_eight_impossible
#print axioms rank_eleven_eight_spoke_highs_empty
end Erdos151.Order67
