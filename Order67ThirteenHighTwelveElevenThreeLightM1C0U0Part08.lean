import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part8 : List (Nat × Nat) := [
  (254164526533664, 4),
  (254164526533728, 4),
  (254164526597152, 67),
  (254164526599200, 67),
  (254164526599264, 67),
  (254164526601248, 67),
  (254164526601312, 67),
  (254164526601376, 357),
  (254228812563488, 4),
  (254230960047136, 4),
  (254231027156000, 4),
  (254231029253152, 4),
  (254231029318688, 66),
  (254231029320736, 66),
  (254231029320800, 21),
  (254233107530784, 4)]

private theorem light_eleven_three_m1_c0_u0_part8_row_0 : elevenReplayComputation 1 3 0 0 254164526533664 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_1 : elevenReplayComputation 1 3 0 0 254164526533728 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_2 : elevenReplayComputation 1 3 0 0 254164526597152 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_3 : elevenReplayComputation 1 3 0 0 254164526599200 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_4 : elevenReplayComputation 1 3 0 0 254164526599264 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_5 : elevenReplayComputation 1 3 0 0 254164526601248 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_6 : elevenReplayComputation 1 3 0 0 254164526601312 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_7 : elevenReplayComputation 1 3 0 0 254164526601376 357 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_8 : elevenReplayComputation 1 3 0 0 254228812563488 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_9 : elevenReplayComputation 1 3 0 0 254230960047136 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_10 : elevenReplayComputation 1 3 0 0 254231027156000 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_11 : elevenReplayComputation 1 3 0 0 254231029253152 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_12 : elevenReplayComputation 1 3 0 0 254231029318688 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_13 : elevenReplayComputation 1 3 0 0 254231029320736 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_14 : elevenReplayComputation 1 3 0 0 254231029320800 21 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part8_row_15 : elevenReplayComputation 1 3 0 0 254233107530784 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part8_checked : light_eleven_three_m1_c0_u0_part8.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part8,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part8_row_0,light_eleven_three_m1_c0_u0_part8_row_1,light_eleven_three_m1_c0_u0_part8_row_2,light_eleven_three_m1_c0_u0_part8_row_3,light_eleven_three_m1_c0_u0_part8_row_4,light_eleven_three_m1_c0_u0_part8_row_5,light_eleven_three_m1_c0_u0_part8_row_6,light_eleven_three_m1_c0_u0_part8_row_7,light_eleven_three_m1_c0_u0_part8_row_8,light_eleven_three_m1_c0_u0_part8_row_9,light_eleven_three_m1_c0_u0_part8_row_10,light_eleven_three_m1_c0_u0_part8_row_11,light_eleven_three_m1_c0_u0_part8_row_12,light_eleven_three_m1_c0_u0_part8_row_13,light_eleven_three_m1_c0_u0_part8_row_14,light_eleven_three_m1_c0_u0_part8_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part8_checked
end Erdos151.Order67.RankTwelveSupport
