import Order67ThirteenHighTwelveTallPairMenu

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 90000


theorem tall_2_34_covered {rs : List Nat} (hr : WideMarkedRows 2 2 34 rs) (ht : wideTall 2 34 (packMasks rs) = true) :
  ∃ tr, positiveFloorTraceRejected (packedCutRows 2 34 (packMasks rs)) ((2^2-1) <<< 2) tr = true := by
  apply tall_floor_group_covered [] _ _ hr ht
  · decide +kernel
  · intro b hb
    contradiction

#print axioms tall_2_34_covered
end Erdos151.Order67.RankTwelveSupport
