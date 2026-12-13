import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part2 : List (Nat × Nat) := [
  (217912785865792, 4),
  (217912785865824, 4),
  (217915972454464, 4),
  (217916006008896, 4),
  (217916007057472, 4),
  (217916007090240, 4),
  (217916007091264, 4),
  (217916007091296, 4),
  (217916106672192, 4),
  (217916107720768, 4),
  (217916107753536, 4),
  (217916107754560, 4),
  (217916107754592, 4),
  (217916110866496, 4),
  (217916110899264, 4),
  (217916110900288, 4)]

private theorem light_eleven_three_m1_c0_u1_part2_row_0 : elevenReplayComputation 1 3 0 1 217912785865792 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_1 : elevenReplayComputation 1 3 0 1 217912785865824 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_2 : elevenReplayComputation 1 3 0 1 217915972454464 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_3 : elevenReplayComputation 1 3 0 1 217916006008896 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_4 : elevenReplayComputation 1 3 0 1 217916007057472 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_5 : elevenReplayComputation 1 3 0 1 217916007090240 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_6 : elevenReplayComputation 1 3 0 1 217916007091264 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_7 : elevenReplayComputation 1 3 0 1 217916007091296 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_8 : elevenReplayComputation 1 3 0 1 217916106672192 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_9 : elevenReplayComputation 1 3 0 1 217916107720768 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_10 : elevenReplayComputation 1 3 0 1 217916107753536 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_11 : elevenReplayComputation 1 3 0 1 217916107754560 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_12 : elevenReplayComputation 1 3 0 1 217916107754592 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_13 : elevenReplayComputation 1 3 0 1 217916110866496 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_14 : elevenReplayComputation 1 3 0 1 217916110899264 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part2_row_15 : elevenReplayComputation 1 3 0 1 217916110900288 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part2_checked : light_eleven_three_m1_c0_u1_part2.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part2,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part2_row_0,light_eleven_three_m1_c0_u1_part2_row_1,light_eleven_three_m1_c0_u1_part2_row_2,light_eleven_three_m1_c0_u1_part2_row_3,light_eleven_three_m1_c0_u1_part2_row_4,light_eleven_three_m1_c0_u1_part2_row_5,light_eleven_three_m1_c0_u1_part2_row_6,light_eleven_three_m1_c0_u1_part2_row_7,light_eleven_three_m1_c0_u1_part2_row_8,light_eleven_three_m1_c0_u1_part2_row_9,light_eleven_three_m1_c0_u1_part2_row_10,light_eleven_three_m1_c0_u1_part2_row_11,light_eleven_three_m1_c0_u1_part2_row_12,light_eleven_three_m1_c0_u1_part2_row_13,light_eleven_three_m1_c0_u1_part2_row_14,light_eleven_three_m1_c0_u1_part2_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part2_checked
end Erdos151.Order67.RankTwelveSupport
