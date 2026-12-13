import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part7 : List (Nat × Nat) := [
  (254198886338688, 4),
  (254198886339712, 886),
  (254198886339744, 869),
  (254199925444736, 4),
  (254199958999168, 4),
  (254199960047744, 4),
  (254199960080512, 4),
  (254199960081536, 4),
  (254199960081568, 869),
  (254199992553600, 4),
  (254199993602176, 4),
  (254199993634944, 4),
  (254199993635968, 4),
  (254199993636000, 4),
  (254199994650752, 4),
  (254199994683520, 4)]

private theorem light_eleven_three_m1_c0_u2_part7_row_0 : elevenReplayComputation 1 3 0 2 254198886338688 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_1 : elevenReplayComputation 1 3 0 2 254198886339712 886 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_2 : elevenReplayComputation 1 3 0 2 254198886339744 869 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_3 : elevenReplayComputation 1 3 0 2 254199925444736 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_4 : elevenReplayComputation 1 3 0 2 254199958999168 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_5 : elevenReplayComputation 1 3 0 2 254199960047744 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_6 : elevenReplayComputation 1 3 0 2 254199960080512 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_7 : elevenReplayComputation 1 3 0 2 254199960081536 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_8 : elevenReplayComputation 1 3 0 2 254199960081568 869 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_9 : elevenReplayComputation 1 3 0 2 254199992553600 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_10 : elevenReplayComputation 1 3 0 2 254199993602176 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_11 : elevenReplayComputation 1 3 0 2 254199993634944 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_12 : elevenReplayComputation 1 3 0 2 254199993635968 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_13 : elevenReplayComputation 1 3 0 2 254199993636000 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_14 : elevenReplayComputation 1 3 0 2 254199994650752 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part7_row_15 : elevenReplayComputation 1 3 0 2 254199994683520 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part7_checked : light_eleven_three_m1_c0_u2_part7.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part7,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part7_row_0,light_eleven_three_m1_c0_u2_part7_row_1,light_eleven_three_m1_c0_u2_part7_row_2,light_eleven_three_m1_c0_u2_part7_row_3,light_eleven_three_m1_c0_u2_part7_row_4,light_eleven_three_m1_c0_u2_part7_row_5,light_eleven_three_m1_c0_u2_part7_row_6,light_eleven_three_m1_c0_u2_part7_row_7,light_eleven_three_m1_c0_u2_part7_row_8,light_eleven_three_m1_c0_u2_part7_row_9,light_eleven_three_m1_c0_u2_part7_row_10,light_eleven_three_m1_c0_u2_part7_row_11,light_eleven_three_m1_c0_u2_part7_row_12,light_eleven_three_m1_c0_u2_part7_row_13,light_eleven_three_m1_c0_u2_part7_row_14,light_eleven_three_m1_c0_u2_part7_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part7_checked
end Erdos151.Order67.RankTwelveSupport
