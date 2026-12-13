import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part2 : List (Nat × Nat) := [
  (217915002623104, 4),
  (217915002623136, 4),
  (217916041728128, 4),
  (217916075282560, 4),
  (217916076331136, 4),
  (217916076363904, 4),
  (217916076364928, 4),
  (217916076364960, 4),
  (217916108836992, 4),
  (217916109885568, 4),
  (217916109918336, 4),
  (217916109919360, 4),
  (217916109919392, 4),
  (217916110934144, 4),
  (217916110966912, 4),
  (217916110967936, 4)]

private theorem light_eleven_three_m1_c0_u2_part2_row_0 : elevenReplayComputation 1 3 0 2 217915002623104 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_1 : elevenReplayComputation 1 3 0 2 217915002623136 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_2 : elevenReplayComputation 1 3 0 2 217916041728128 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_3 : elevenReplayComputation 1 3 0 2 217916075282560 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_4 : elevenReplayComputation 1 3 0 2 217916076331136 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_5 : elevenReplayComputation 1 3 0 2 217916076363904 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_6 : elevenReplayComputation 1 3 0 2 217916076364928 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_7 : elevenReplayComputation 1 3 0 2 217916076364960 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_8 : elevenReplayComputation 1 3 0 2 217916108836992 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_9 : elevenReplayComputation 1 3 0 2 217916109885568 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_10 : elevenReplayComputation 1 3 0 2 217916109918336 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_11 : elevenReplayComputation 1 3 0 2 217916109919360 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_12 : elevenReplayComputation 1 3 0 2 217916109919392 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_13 : elevenReplayComputation 1 3 0 2 217916110934144 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_14 : elevenReplayComputation 1 3 0 2 217916110966912 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part2_row_15 : elevenReplayComputation 1 3 0 2 217916110967936 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part2_checked : light_eleven_three_m1_c0_u2_part2.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part2,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part2_row_0,light_eleven_three_m1_c0_u2_part2_row_1,light_eleven_three_m1_c0_u2_part2_row_2,light_eleven_three_m1_c0_u2_part2_row_3,light_eleven_three_m1_c0_u2_part2_row_4,light_eleven_three_m1_c0_u2_part2_row_5,light_eleven_three_m1_c0_u2_part2_row_6,light_eleven_three_m1_c0_u2_part2_row_7,light_eleven_three_m1_c0_u2_part2_row_8,light_eleven_three_m1_c0_u2_part2_row_9,light_eleven_three_m1_c0_u2_part2_row_10,light_eleven_three_m1_c0_u2_part2_row_11,light_eleven_three_m1_c0_u2_part2_row_12,light_eleven_three_m1_c0_u2_part2_row_13,light_eleven_three_m1_c0_u2_part2_row_14,light_eleven_three_m1_c0_u2_part2_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part2_checked
end Erdos151.Order67.RankTwelveSupport
