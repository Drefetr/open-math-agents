import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part1 : List (Nat × Nat) := [
  (214511171766336, 4),
  (214511171767360, 10358),
  (214511171767392, 10085),
  (217774238533696, 4),
  (217808598272064, 4),
  (217809672013888, 4),
  (217809705568320, 4),
  (217809706616896, 4),
  (217809706649664, 4),
  (217809706650688, 4),
  (217809706650720, 2651731),
  (217911677487168, 4),
  (217912751228992, 4),
  (217912784783424, 4),
  (217912785832000, 4),
  (217912785864768, 4)]

private theorem light_eleven_three_m1_c0_u1_part1_row_0 : elevenReplayComputation 1 3 0 1 214511171766336 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_1 : elevenReplayComputation 1 3 0 1 214511171767360 10358 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_2 : elevenReplayComputation 1 3 0 1 214511171767392 10085 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_3 : elevenReplayComputation 1 3 0 1 217774238533696 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_4 : elevenReplayComputation 1 3 0 1 217808598272064 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_5 : elevenReplayComputation 1 3 0 1 217809672013888 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_6 : elevenReplayComputation 1 3 0 1 217809705568320 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_7 : elevenReplayComputation 1 3 0 1 217809706616896 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_8 : elevenReplayComputation 1 3 0 1 217809706649664 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_9 : elevenReplayComputation 1 3 0 1 217809706650688 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_10 : elevenReplayComputation 1 3 0 1 217809706650720 2651731 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_11 : elevenReplayComputation 1 3 0 1 217911677487168 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_12 : elevenReplayComputation 1 3 0 1 217912751228992 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_13 : elevenReplayComputation 1 3 0 1 217912784783424 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_14 : elevenReplayComputation 1 3 0 1 217912785832000 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part1_row_15 : elevenReplayComputation 1 3 0 1 217912785864768 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part1_checked : light_eleven_three_m1_c0_u1_part1.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part1,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part1_row_0,light_eleven_three_m1_c0_u1_part1_row_1,light_eleven_three_m1_c0_u1_part1_row_2,light_eleven_three_m1_c0_u1_part1_row_3,light_eleven_three_m1_c0_u1_part1_row_4,light_eleven_three_m1_c0_u1_part1_row_5,light_eleven_three_m1_c0_u1_part1_row_6,light_eleven_three_m1_c0_u1_part1_row_7,light_eleven_three_m1_c0_u1_part1_row_8,light_eleven_three_m1_c0_u1_part1_row_9,light_eleven_three_m1_c0_u1_part1_row_10,light_eleven_three_m1_c0_u1_part1_row_11,light_eleven_three_m1_c0_u1_part1_row_12,light_eleven_three_m1_c0_u1_part1_row_13,light_eleven_three_m1_c0_u1_part1_row_14,light_eleven_three_m1_c0_u1_part1_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part1_checked
end Erdos151.Order67.RankTwelveSupport
