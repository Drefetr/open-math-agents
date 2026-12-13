import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part1 : List (Nat × Nat) := [
  (214511171767296, 630),
  (217774238533632, 4),
  (217808598272000, 4),
  (217809672013824, 67),
  (217809705568256, 67),
  (217809706616832, 67),
  (217809706649600, 10631),
  (217809706650624, 10358),
  (217911677487104, 4),
  (217912751228928, 4),
  (217912784783360, 67),
  (217912785831936, 67),
  (217912785864704, 67),
  (217912785865728, 10358),
  (217915972454400, 4),
  (217916006008832, 4)]

private theorem light_eleven_three_m2_c0_u1_part1_row_0 : elevenReplayComputation 2 3 0 1 214511171767296 630 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_1 : elevenReplayComputation 2 3 0 1 217774238533632 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_2 : elevenReplayComputation 2 3 0 1 217808598272000 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_3 : elevenReplayComputation 2 3 0 1 217809672013824 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_4 : elevenReplayComputation 2 3 0 1 217809705568256 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_5 : elevenReplayComputation 2 3 0 1 217809706616832 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_6 : elevenReplayComputation 2 3 0 1 217809706649600 10631 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_7 : elevenReplayComputation 2 3 0 1 217809706650624 10358 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_8 : elevenReplayComputation 2 3 0 1 217911677487104 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_9 : elevenReplayComputation 2 3 0 1 217912751228928 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_10 : elevenReplayComputation 2 3 0 1 217912784783360 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_11 : elevenReplayComputation 2 3 0 1 217912785831936 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_12 : elevenReplayComputation 2 3 0 1 217912785864704 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_13 : elevenReplayComputation 2 3 0 1 217912785865728 10358 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_14 : elevenReplayComputation 2 3 0 1 217915972454400 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part1_row_15 : elevenReplayComputation 2 3 0 1 217916006008832 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part1_checked : light_eleven_three_m2_c0_u1_part1.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part1,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part1_row_0,light_eleven_three_m2_c0_u1_part1_row_1,light_eleven_three_m2_c0_u1_part1_row_2,light_eleven_three_m2_c0_u1_part1_row_3,light_eleven_three_m2_c0_u1_part1_row_4,light_eleven_three_m2_c0_u1_part1_row_5,light_eleven_three_m2_c0_u1_part1_row_6,light_eleven_three_m2_c0_u1_part1_row_7,light_eleven_three_m2_c0_u1_part1_row_8,light_eleven_three_m2_c0_u1_part1_row_9,light_eleven_three_m2_c0_u1_part1_row_10,light_eleven_three_m2_c0_u1_part1_row_11,light_eleven_three_m2_c0_u1_part1_row_12,light_eleven_three_m2_c0_u1_part1_row_13,light_eleven_three_m2_c0_u1_part1_row_14,light_eleven_three_m2_c0_u1_part1_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part1_checked
end Erdos151.Order67.RankTwelveSupport
