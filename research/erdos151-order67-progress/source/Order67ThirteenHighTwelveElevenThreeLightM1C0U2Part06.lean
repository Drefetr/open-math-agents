import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part6 : List (Nat × Nat) := [
  (253100483089568, 14181),
  (253100483090560, 886),
  (253100483090592, 14181),
  (253100483090624, 869),
  (254129058484352, 4),
  (254163418222720, 4),
  (254164491964544, 4),
  (254164525518976, 4),
  (254164526567552, 4),
  (254164526600320, 903),
  (254164526601344, 886),
  (254164526601376, 869),
  (254197777961088, 4),
  (254198851702912, 4),
  (254198885257344, 4),
  (254198886305920, 4)]

private theorem light_eleven_three_m1_c0_u2_part6_row_0 : elevenReplayComputation 1 3 0 2 253100483089568 14181 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_1 : elevenReplayComputation 1 3 0 2 253100483090560 886 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_2 : elevenReplayComputation 1 3 0 2 253100483090592 14181 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_3 : elevenReplayComputation 1 3 0 2 253100483090624 869 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_4 : elevenReplayComputation 1 3 0 2 254129058484352 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_5 : elevenReplayComputation 1 3 0 2 254163418222720 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_6 : elevenReplayComputation 1 3 0 2 254164491964544 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_7 : elevenReplayComputation 1 3 0 2 254164525518976 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_8 : elevenReplayComputation 1 3 0 2 254164526567552 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_9 : elevenReplayComputation 1 3 0 2 254164526600320 903 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_10 : elevenReplayComputation 1 3 0 2 254164526601344 886 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_11 : elevenReplayComputation 1 3 0 2 254164526601376 869 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_12 : elevenReplayComputation 1 3 0 2 254197777961088 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_13 : elevenReplayComputation 1 3 0 2 254198851702912 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_14 : elevenReplayComputation 1 3 0 2 254198885257344 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part6_row_15 : elevenReplayComputation 1 3 0 2 254198886305920 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part6_checked : light_eleven_three_m1_c0_u2_part6.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part6,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part6_row_0,light_eleven_three_m1_c0_u2_part6_row_1,light_eleven_three_m1_c0_u2_part6_row_2,light_eleven_three_m1_c0_u2_part6_row_3,light_eleven_three_m1_c0_u2_part6_row_4,light_eleven_three_m1_c0_u2_part6_row_5,light_eleven_three_m1_c0_u2_part6_row_6,light_eleven_three_m1_c0_u2_part6_row_7,light_eleven_three_m1_c0_u2_part6_row_8,light_eleven_three_m1_c0_u2_part6_row_9,light_eleven_three_m1_c0_u2_part6_row_10,light_eleven_three_m1_c0_u2_part6_row_11,light_eleven_three_m1_c0_u2_part6_row_12,light_eleven_three_m1_c0_u2_part6_row_13,light_eleven_three_m1_c0_u2_part6_row_14,light_eleven_three_m1_c0_u2_part6_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part6_checked
end Erdos151.Order67.RankTwelveSupport
