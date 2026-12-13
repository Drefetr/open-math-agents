import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part6 : List (Nat × Nat) := [
  (253100483087456, 67),
  (253100483090496, 67),
  (253100483090528, 10085),
  (253100483090624, 613),
  (254058122250304, 4),
  (254092481988672, 4),
  (254093555730496, 4),
  (254093589284928, 4),
  (254093590333504, 4),
  (254093590366272, 647),
  (254093590367296, 630),
  (254093590367328, 613),
  (254195561203776, 4),
  (254196634945600, 4),
  (254196668500032, 4),
  (254196669548608, 4)]

private theorem light_eleven_three_m1_c0_u1_part6_row_0 : elevenReplayComputation 1 3 0 1 253100483087456 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_1 : elevenReplayComputation 1 3 0 1 253100483090496 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_2 : elevenReplayComputation 1 3 0 1 253100483090528 10085 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_3 : elevenReplayComputation 1 3 0 1 253100483090624 613 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_4 : elevenReplayComputation 1 3 0 1 254058122250304 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_5 : elevenReplayComputation 1 3 0 1 254092481988672 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_6 : elevenReplayComputation 1 3 0 1 254093555730496 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_7 : elevenReplayComputation 1 3 0 1 254093589284928 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_8 : elevenReplayComputation 1 3 0 1 254093590333504 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_9 : elevenReplayComputation 1 3 0 1 254093590366272 647 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_10 : elevenReplayComputation 1 3 0 1 254093590367296 630 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_11 : elevenReplayComputation 1 3 0 1 254093590367328 613 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_12 : elevenReplayComputation 1 3 0 1 254195561203776 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_13 : elevenReplayComputation 1 3 0 1 254196634945600 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_14 : elevenReplayComputation 1 3 0 1 254196668500032 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part6_row_15 : elevenReplayComputation 1 3 0 1 254196669548608 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part6_checked : light_eleven_three_m1_c0_u1_part6.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part6,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part6_row_0,light_eleven_three_m1_c0_u1_part6_row_1,light_eleven_three_m1_c0_u1_part6_row_2,light_eleven_three_m1_c0_u1_part6_row_3,light_eleven_three_m1_c0_u1_part6_row_4,light_eleven_three_m1_c0_u1_part6_row_5,light_eleven_three_m1_c0_u1_part6_row_6,light_eleven_three_m1_c0_u1_part6_row_7,light_eleven_three_m1_c0_u1_part6_row_8,light_eleven_three_m1_c0_u1_part6_row_9,light_eleven_three_m1_c0_u1_part6_row_10,light_eleven_three_m1_c0_u1_part6_row_11,light_eleven_three_m1_c0_u1_part6_row_12,light_eleven_three_m1_c0_u1_part6_row_13,light_eleven_three_m1_c0_u1_part6_row_14,light_eleven_three_m1_c0_u1_part6_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part6_checked
end Erdos151.Order67.RankTwelveSupport
