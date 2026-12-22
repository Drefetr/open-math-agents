import Order67ThirteenHighTwelveElevenThreeCoreM1C2176U0Part00
import Order67ThirteenHighTwelveElevenThreeCoreM1C2176U0Part01
import Order67ThirteenHighTwelveElevenThreeCoreM1C2176U0Part02
import Order67ThirteenHighTwelveElevenThreeCoreM1C2176U0Part03

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem eleven_three_m1_c2176_u0_covered {rows : List Nat} (hr : MarkedRootRows 1 3 2176 0 rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows 3 2176 (packMasks rows)) ((2^1-1) <<< 3) 0 tr = true := by
  apply eleven_group_covered [eleven_three_m1_c2176_u0_part0, eleven_three_m1_c2176_u0_part1, eleven_three_m1_c2176_u0_part2, eleven_three_m1_c2176_u0_part3] _ _ hr
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact eleven_three_m1_c2176_u0_part0_checked
    · exact eleven_three_m1_c2176_u0_part1_checked
    · exact eleven_three_m1_c2176_u0_part2_checked
    · exact eleven_three_m1_c2176_u0_part3_checked

#print axioms eleven_three_m1_c2176_u0_covered

end Erdos151.Order67.RankTwelveSupport
