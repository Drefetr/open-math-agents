import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part4 : List (Nat × Nat) := [
  (253029546856576, 4),
  (253063906594944, 4),
  (253064980336768, 4),
  (253065013891200, 4),
  (253065014939776, 4),
  (253065014972544, 4),
  (253065014973568, 14454),
  (253065014973600, 14181),
  (253098266333312, 4),
  (253099340075136, 4),
  (253099373629568, 4),
  (253099374678144, 4),
  (253099374710912, 4),
  (253099374711936, 4),
  (253099374711968, 14181),
  (253100413816960, 4)]

private theorem light_eleven_three_m1_c0_u2_part4_row_0 : elevenReplayComputation 1 3 0 2 253029546856576 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_1 : elevenReplayComputation 1 3 0 2 253063906594944 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_2 : elevenReplayComputation 1 3 0 2 253064980336768 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_3 : elevenReplayComputation 1 3 0 2 253065013891200 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_4 : elevenReplayComputation 1 3 0 2 253065014939776 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_5 : elevenReplayComputation 1 3 0 2 253065014972544 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_6 : elevenReplayComputation 1 3 0 2 253065014973568 14454 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_7 : elevenReplayComputation 1 3 0 2 253065014973600 14181 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_8 : elevenReplayComputation 1 3 0 2 253098266333312 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_9 : elevenReplayComputation 1 3 0 2 253099340075136 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_10 : elevenReplayComputation 1 3 0 2 253099373629568 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_11 : elevenReplayComputation 1 3 0 2 253099374678144 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_12 : elevenReplayComputation 1 3 0 2 253099374710912 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_13 : elevenReplayComputation 1 3 0 2 253099374711936 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_14 : elevenReplayComputation 1 3 0 2 253099374711968 14181 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part4_row_15 : elevenReplayComputation 1 3 0 2 253100413816960 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part4_checked : light_eleven_three_m1_c0_u2_part4.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part4,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part4_row_0,light_eleven_three_m1_c0_u2_part4_row_1,light_eleven_three_m1_c0_u2_part4_row_2,light_eleven_three_m1_c0_u2_part4_row_3,light_eleven_three_m1_c0_u2_part4_row_4,light_eleven_three_m1_c0_u2_part4_row_5,light_eleven_three_m1_c0_u2_part4_row_6,light_eleven_three_m1_c0_u2_part4_row_7,light_eleven_three_m1_c0_u2_part4_row_8,light_eleven_three_m1_c0_u2_part4_row_9,light_eleven_three_m1_c0_u2_part4_row_10,light_eleven_three_m1_c0_u2_part4_row_11,light_eleven_three_m1_c0_u2_part4_row_12,light_eleven_three_m1_c0_u2_part4_row_13,light_eleven_three_m1_c0_u2_part4_row_14,light_eleven_three_m1_c0_u2_part4_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part4_checked
end Erdos151.Order67.RankTwelveSupport
