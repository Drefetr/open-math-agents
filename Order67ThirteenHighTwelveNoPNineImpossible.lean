import Order67ThirteenHighTwelveNoPNineMixedOnePairFinish
import Order67ThirteenHighTwelveNoPNineMixedOnePairIsolate
import Order67ThirteenHighTwelveNoPNineMixedTwoPairs
import Order67ThirteenHighTwelveNoPNineMixedFourDouble
import Order67ThirteenHighTwelveNoPNineMixedTripleStarFinish

/-! Every number of pairs and isolates permitted by the nine-mark probes is impossible. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_p_nine_eight_spokes_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9) : False := by
  obtain ⟨u,huH,hu8,p,hpH,hp8,hup⟩ := rank_twelve_no_p_nine_has_mixed_edge ctx hH hAlpha hP h9
  have hupB := rank_twelve_no_p_nine_mixed_bare ctx hH hAlpha hP h9 huH hu8 hpH hp8 hup
  obtain ⟨K⟩ := NineMixedProbe.exists_probe ctx hH hAlpha hP h9 huH hu8 hpH hp8 hup
  have hL : 0 < (noPMixedLeaves G H p).card := card_pos.mpr
    ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨huH,hu8⟩,flipBare hupB⟩⟩
  have hM := K.pair_member_count ctx hH hAlpha hP huH hu8 hpH hp8 hupB
  have hC := (K.leaf_count ctx hH hAlpha hP h9 huH hu8 hpH hp8 hupB).2.1
  have hI := K.isolate_count_le_one ctx hH hAlpha hP h9 huH hu8 hpH hp8 hupB
  have hPairs : (noPEightPairMembers G H).card = 0 ∨ (noPEightPairMembers G H).card = 2 ∨
      (noPEightPairMembers G H).card = 4 := by omega
  rcases hPairs with hM0 | hM2 | hM4
  · by_cases hI0 : (noPEightIsolates G H).card = 0
    · exact rank_twelve_no_p_nine_zero_pairs_zero_isolates_impossible ctx hH hAlpha hP h9 hM0 hI0
    · exact rank_twelve_no_p_nine_zero_pairs_one_isolate_impossible ctx hH hAlpha hP h9 hM0 (by omega)
  · by_cases hI0 : (noPEightIsolates G H).card = 0
    · exact rank_twelve_no_p_nine_one_pair_zero_isolates_impossible ctx hH hAlpha hP h9 hM2 hI0
    · exact rank_twelve_no_p_nine_one_pair_one_isolate_impossible ctx hH hAlpha hP h9 hM2 (by omega)
  · exact rank_twelve_no_p_nine_two_eight_pairs_impossible ctx hH hAlpha hP h9 hM4

#print axioms rank_twelve_no_p_nine_eight_spokes_impossible
end Erdos151.Order67
