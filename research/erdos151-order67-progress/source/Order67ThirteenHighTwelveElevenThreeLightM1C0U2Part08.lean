import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part8 : List (Nat × Nat) := [
  (254199994684544, 4),
  (254199994684576, 4),
  (254199994716288, 903),
  (254199994717312, 886),
  (254199994717344, 869),
  (254199994718336, 886),
  (254199994718368, 869),
  (254199994718400, 869),
  (254232137699456, 4),
  (254233211441280, 4),
  (254233244995712, 4),
  (254233246044288, 4),
  (254233246077056, 55),
  (254233246078080, 54),
  (254233246078112, 53),
  (254234285183104, 4)]

private theorem light_eleven_three_m1_c0_u2_part8_row_0 : elevenReplayComputation 1 3 0 2 254199994684544 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_1 : elevenReplayComputation 1 3 0 2 254199994684576 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_2 : elevenReplayComputation 1 3 0 2 254199994716288 903 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_3 : elevenReplayComputation 1 3 0 2 254199994717312 886 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_4 : elevenReplayComputation 1 3 0 2 254199994717344 869 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_5 : elevenReplayComputation 1 3 0 2 254199994718336 886 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_6 : elevenReplayComputation 1 3 0 2 254199994718368 869 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_7 : elevenReplayComputation 1 3 0 2 254199994718400 869 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_8 : elevenReplayComputation 1 3 0 2 254232137699456 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_9 : elevenReplayComputation 1 3 0 2 254233211441280 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_10 : elevenReplayComputation 1 3 0 2 254233244995712 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_11 : elevenReplayComputation 1 3 0 2 254233246044288 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_12 : elevenReplayComputation 1 3 0 2 254233246077056 55 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_13 : elevenReplayComputation 1 3 0 2 254233246078080 54 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_14 : elevenReplayComputation 1 3 0 2 254233246078112 53 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part8_row_15 : elevenReplayComputation 1 3 0 2 254234285183104 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part8_checked : light_eleven_three_m1_c0_u2_part8.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part8,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part8_row_0,light_eleven_three_m1_c0_u2_part8_row_1,light_eleven_three_m1_c0_u2_part8_row_2,light_eleven_three_m1_c0_u2_part8_row_3,light_eleven_three_m1_c0_u2_part8_row_4,light_eleven_three_m1_c0_u2_part8_row_5,light_eleven_three_m1_c0_u2_part8_row_6,light_eleven_three_m1_c0_u2_part8_row_7,light_eleven_three_m1_c0_u2_part8_row_8,light_eleven_three_m1_c0_u2_part8_row_9,light_eleven_three_m1_c0_u2_part8_row_10,light_eleven_three_m1_c0_u2_part8_row_11,light_eleven_three_m1_c0_u2_part8_row_12,light_eleven_three_m1_c0_u2_part8_row_13,light_eleven_three_m1_c0_u2_part8_row_14,light_eleven_three_m1_c0_u2_part8_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part8_checked
end Erdos151.Order67.RankTwelveSupport
