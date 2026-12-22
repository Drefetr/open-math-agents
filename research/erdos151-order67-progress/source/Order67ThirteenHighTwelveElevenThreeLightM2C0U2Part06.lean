import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part6 : List (Nat × Nat) := [
  (254199960047616, 4),
  (254199960080384, 4),
  (254199960081408, 4),
  (254199992553472, 4),
  (254199993602048, 4),
  (254199993634816, 4),
  (254199993635840, 54),
  (254199994650624, 4),
  (254199994683392, 4),
  (254199994684416, 4),
  (254199994716160, 55),
  (254199994717184, 54),
  (254199994718208, 54),
  (254232137699328, 3),
  (254233211441152, 3),
  (254233244995584, 3)]

private theorem light_eleven_three_m2_c0_u2_part6_row_0 : elevenReplayComputation 2 3 0 2 254199960047616 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_1 : elevenReplayComputation 2 3 0 2 254199960080384 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_2 : elevenReplayComputation 2 3 0 2 254199960081408 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_3 : elevenReplayComputation 2 3 0 2 254199992553472 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_4 : elevenReplayComputation 2 3 0 2 254199993602048 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_5 : elevenReplayComputation 2 3 0 2 254199993634816 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_6 : elevenReplayComputation 2 3 0 2 254199993635840 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_7 : elevenReplayComputation 2 3 0 2 254199994650624 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_8 : elevenReplayComputation 2 3 0 2 254199994683392 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_9 : elevenReplayComputation 2 3 0 2 254199994684416 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_10 : elevenReplayComputation 2 3 0 2 254199994716160 55 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_11 : elevenReplayComputation 2 3 0 2 254199994717184 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_12 : elevenReplayComputation 2 3 0 2 254199994718208 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_13 : elevenReplayComputation 2 3 0 2 254232137699328 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_14 : elevenReplayComputation 2 3 0 2 254233211441152 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part6_row_15 : elevenReplayComputation 2 3 0 2 254233244995584 3 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part6_checked : light_eleven_three_m2_c0_u2_part6.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part6,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part6_row_0,light_eleven_three_m2_c0_u2_part6_row_1,light_eleven_three_m2_c0_u2_part6_row_2,light_eleven_three_m2_c0_u2_part6_row_3,light_eleven_three_m2_c0_u2_part6_row_4,light_eleven_three_m2_c0_u2_part6_row_5,light_eleven_three_m2_c0_u2_part6_row_6,light_eleven_three_m2_c0_u2_part6_row_7,light_eleven_three_m2_c0_u2_part6_row_8,light_eleven_three_m2_c0_u2_part6_row_9,light_eleven_three_m2_c0_u2_part6_row_10,light_eleven_three_m2_c0_u2_part6_row_11,light_eleven_three_m2_c0_u2_part6_row_12,light_eleven_three_m2_c0_u2_part6_row_13,light_eleven_three_m2_c0_u2_part6_row_14,light_eleven_three_m2_c0_u2_part6_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part6_checked
end Erdos151.Order67.RankTwelveSupport
