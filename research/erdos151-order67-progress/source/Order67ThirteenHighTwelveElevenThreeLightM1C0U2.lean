import Order67ThirteenHighTwelveElevenReplayEquality
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part00
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part01
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part02
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part03
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part04
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part05
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part06
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part07
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part08
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part09
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part10
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part11
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part12
import Order67ThirteenHighTwelveElevenThreeLightM1C0U2Part13

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

theorem light_eleven_three_m1_c0_u2_covered {rows : List Nat} (hr : MarkedRootRows 1 3 0 2 rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows 3 0 (packMasks rows)) ((2^1-1) <<< 3) 2 tr = true := by
  apply eleven_group_covered [light_eleven_three_m1_c0_u2_part0, light_eleven_three_m1_c0_u2_part1, light_eleven_three_m1_c0_u2_part2, light_eleven_three_m1_c0_u2_part3, light_eleven_three_m1_c0_u2_part4, light_eleven_three_m1_c0_u2_part5, light_eleven_three_m1_c0_u2_part6, light_eleven_three_m1_c0_u2_part7, light_eleven_three_m1_c0_u2_part8, light_eleven_three_m1_c0_u2_part9, light_eleven_three_m1_c0_u2_part10, light_eleven_three_m1_c0_u2_part11, light_eleven_three_m1_c0_u2_part12, light_eleven_three_m1_c0_u2_part13] _ _ hr
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part0_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part1_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part2_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part3_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part4_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part5_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part6_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part7_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part8_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part9_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part10_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part11_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part12_checked
    · simpa only [eleven_group_replay_eq_computation] using light_eleven_three_m1_c0_u2_part13_checked

#print axioms light_eleven_three_m1_c0_u2_covered

end Erdos151.Order67.RankTwelveSupport
