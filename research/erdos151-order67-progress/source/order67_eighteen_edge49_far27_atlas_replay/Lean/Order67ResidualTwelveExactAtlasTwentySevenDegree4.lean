import Order67ResidualTwelveExactAtlasTwentySevenPhysical
import Order67FourFiveEighteenEdge49Far27Replay
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch02
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch03
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch04
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch05
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch06
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch07
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch08
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch09
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch10
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch11

/-! Exact atlas coverage for the 27-edge, twelve-vertex `(4,4)` graphs. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem coverOutside40 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[40]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp

private theorem coverOutside46 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[46]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S46N6.pairCovered

private theorem coverOutside55 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[55]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S55N6.pairCovered

private theorem coverOutside56 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · exact ResidualTwelveTwentySeven.S56N1.pairCovered
  · exact ResidualTwelveTwentySeven.S56N2.pairCovered
  · exact ResidualTwelveTwentySeven.S56N3.pairCovered
  · exact ResidualTwelveTwentySeven.S56N4.pairCovered
  · exact ResidualTwelveTwentySeven.S56N5.pairCovered
  · exact ResidualTwelveTwentySeven.S56N6.pairCovered

private theorem coverOutside57 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[57]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S57N2.pairCovered
  · exact ResidualTwelveTwentySeven.S57N3.pairCovered
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S57N6.pairCovered

private theorem coverOutside63 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[63]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · exact ResidualTwelveTwentySeven.S63N1.pairCovered
  · exact ResidualTwelveTwentySeven.S63N2.pairCovered
  · exact ResidualTwelveTwentySeven.S63N3.pairCovered
  · exact ResidualTwelveTwentySeven.S63N4.pairCovered
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S63N6.pairCovered

private theorem coverOutside70 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[70]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S70N2.pairCovered
  · exact ResidualTwelveTwentySeven.S70N3.pairCovered
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S70N6.pairCovered

private theorem coverOutside76 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[76]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · exact ResidualTwelveTwentySeven.S76N1.pairCovered
  · exact ResidualTwelveTwentySeven.S76N2.pairCovered
  · exact ResidualTwelveTwentySeven.S76N3.pairCovered
  · exact ResidualTwelveTwentySeven.S76N4.pairCovered
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S76N6.pairCovered

private theorem coverOutside88 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[88]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S88N2.pairCovered
  · exact ResidualTwelveTwentySeven.S88N3.pairCovered
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S88N6.pairCovered

theorem residual_twelve_twenty_seven_degree4_covered :
    ResidualTwelveTwentySevenCutsCovered 7 4 107 7 atlasLevel7Rows atlasLevel4Rows
      residualAtlasGood7 residualAtlasGood4 eighteenEdge49Far27Labels := by
  intro iS iN hi hj
  change ResidualTwelveTwentySevenPairCovered 7 4 (atlasLevel7Rows[iS.val]?.getD #[])
    (atlasLevel4Rows[iN.val]?.getD #[]) eighteenEdge49Far27Labels
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi | hi | hi | hi | hi | hi | hi
  all_goals simp only [hi]
  · exact coverOutside40 iN hj
  · exact coverOutside46 iN hj
  · exact coverOutside55 iN hj
  · exact coverOutside56 iN hj
  · exact coverOutside57 iN hj
  · exact coverOutside63 iN hj
  · exact coverOutside70 iN hj
  · exact coverOutside76 iN hj
  · exact coverOutside88 iN hj

#print axioms residual_twelve_twenty_seven_degree4_covered

end Erdos151.Order67
