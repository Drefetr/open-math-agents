import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part5 : List (Nat × Nat) := [
  (253100483090432, 38),
  (254058122250240, 4),
  (254092481988608, 4),
  (254093555730432, 4),
  (254093589284864, 4),
  (254093590333440, 4),
  (254093590366208, 39),
  (254093590367232, 38),
  (254195561203712, 4),
  (254196634945536, 4),
  (254196668499968, 4),
  (254196669548544, 4),
  (254196669581312, 4),
  (254196669582336, 38),
  (254199856171008, 4),
  (254199889725440, 4)]

private theorem light_eleven_three_m2_c0_u1_part5_row_0 : elevenReplayComputation 2 3 0 1 253100483090432 38 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_1 : elevenReplayComputation 2 3 0 1 254058122250240 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_2 : elevenReplayComputation 2 3 0 1 254092481988608 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_3 : elevenReplayComputation 2 3 0 1 254093555730432 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_4 : elevenReplayComputation 2 3 0 1 254093589284864 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_5 : elevenReplayComputation 2 3 0 1 254093590333440 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_6 : elevenReplayComputation 2 3 0 1 254093590366208 39 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_7 : elevenReplayComputation 2 3 0 1 254093590367232 38 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_8 : elevenReplayComputation 2 3 0 1 254195561203712 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_9 : elevenReplayComputation 2 3 0 1 254196634945536 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_10 : elevenReplayComputation 2 3 0 1 254196668499968 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_11 : elevenReplayComputation 2 3 0 1 254196669548544 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_12 : elevenReplayComputation 2 3 0 1 254196669581312 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_13 : elevenReplayComputation 2 3 0 1 254196669582336 38 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_14 : elevenReplayComputation 2 3 0 1 254199856171008 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part5_row_15 : elevenReplayComputation 2 3 0 1 254199889725440 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part5_checked : light_eleven_three_m2_c0_u1_part5.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part5,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part5_row_0,light_eleven_three_m2_c0_u1_part5_row_1,light_eleven_three_m2_c0_u1_part5_row_2,light_eleven_three_m2_c0_u1_part5_row_3,light_eleven_three_m2_c0_u1_part5_row_4,light_eleven_three_m2_c0_u1_part5_row_5,light_eleven_three_m2_c0_u1_part5_row_6,light_eleven_three_m2_c0_u1_part5_row_7,light_eleven_three_m2_c0_u1_part5_row_8,light_eleven_three_m2_c0_u1_part5_row_9,light_eleven_three_m2_c0_u1_part5_row_10,light_eleven_three_m2_c0_u1_part5_row_11,light_eleven_three_m2_c0_u1_part5_row_12,light_eleven_three_m2_c0_u1_part5_row_13,light_eleven_three_m2_c0_u1_part5_row_14,light_eleven_three_m2_c0_u1_part5_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part5_checked
end Erdos151.Order67.RankTwelveSupport
