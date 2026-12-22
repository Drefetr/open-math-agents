import Order67ResidualTwelveExactAtlasTwentySevenPhysical
import Order67FourFiveEighteenEdge49Far27Replay
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch00
import Order67ResidualTwelveExactAtlasTwentySevenGraphBatch01

/-! Exact atlas coverage for the 27-edge, twelve-vertex `(4,4)` graphs. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem coverOutside211 (i : Fin 3) (hi : i.val ∈ allAtlasThree) :
    ResidualTwelveTwentySevenPairCovered 8 3 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel3Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [allAtlasThree, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi
  all_goals simp only [hi]
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · exact ResidualTwelveTwentySeven.S211N1.pairCovered
  · exact ResidualTwelveTwentySeven.S211N2.pairCovered

private theorem coverOutside215 (i : Fin 3) (hi : i.val ∈ allAtlasThree) :
    ResidualTwelveTwentySevenPairCovered 8 3 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel3Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [allAtlasThree, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi
  all_goals simp only [hi]
  · exact ResidualTwelveTwentySeven.S215N0.pairCovered
  · exact ResidualTwelveTwentySeven.S215N1.pairCovered
  · exact ResidualTwelveTwentySeven.S215N2.pairCovered

private theorem coverOutside243 (i : Fin 3) (hi : i.val ∈ allAtlasThree) :
    ResidualTwelveTwentySevenPairCovered 8 3 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel3Rows[i.val]?.getD #[]) eighteenEdge49Far27Labels := by
  simp only [allAtlasThree, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi
  all_goals simp only [hi]
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_twenty_seven_pair_of_profiles (profiles := []) (by decide +kernel)
    simp

theorem residual_twelve_twenty_seven_degree3_covered :
    ResidualTwelveTwentySevenCutsCovered 8 3 410 3 atlasLevel8Rows atlasLevel3Rows
      residualAtlasGood8 allAtlasThree eighteenEdge49Far27Labels := by
  intro iS iN hi hj
  change ResidualTwelveTwentySevenPairCovered 8 3 (atlasLevel8Rows[iS.val]?.getD #[])
    (atlasLevel3Rows[iN.val]?.getD #[]) eighteenEdge49Far27Labels
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi | hi
  all_goals simp only [hi]
  · exact coverOutside211 iN hj
  · exact coverOutside215 iN hj
  · exact coverOutside243 iN hj

#print axioms residual_twelve_twenty_seven_degree3_covered

end Erdos151.Order67
