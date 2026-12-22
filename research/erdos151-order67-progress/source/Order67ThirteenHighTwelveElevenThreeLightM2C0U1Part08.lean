import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part8 : List (Nat × Nat) := [
  (254234354453504, 2),
  (254234354456576, 2),
  (254235289651200, 2),
  (254235323205632, 2),
  (254235324254208, 2),
  (254235324286976, 2),
  (254235324288000, 2),
  (254235423868928, 2),
  (254235424917504, 2),
  (254235424950272, 2),
  (254235424951296, 2),
  (254235428063232, 2),
  (254235428096000, 2),
  (254235428097024, 2),
  (254235428194304, 2),
  (254235428195328, 2)]

private theorem light_eleven_three_m2_c0_u1_part8_row_0 : elevenReplayComputation 2 3 0 1 254234354453504 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_1 : elevenReplayComputation 2 3 0 1 254234354456576 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_2 : elevenReplayComputation 2 3 0 1 254235289651200 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_3 : elevenReplayComputation 2 3 0 1 254235323205632 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_4 : elevenReplayComputation 2 3 0 1 254235324254208 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_5 : elevenReplayComputation 2 3 0 1 254235324286976 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_6 : elevenReplayComputation 2 3 0 1 254235324288000 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_7 : elevenReplayComputation 2 3 0 1 254235423868928 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_8 : elevenReplayComputation 2 3 0 1 254235424917504 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_9 : elevenReplayComputation 2 3 0 1 254235424950272 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_10 : elevenReplayComputation 2 3 0 1 254235424951296 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_11 : elevenReplayComputation 2 3 0 1 254235428063232 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_12 : elevenReplayComputation 2 3 0 1 254235428096000 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_13 : elevenReplayComputation 2 3 0 1 254235428097024 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_14 : elevenReplayComputation 2 3 0 1 254235428194304 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part8_row_15 : elevenReplayComputation 2 3 0 1 254235428195328 2 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part8_checked : light_eleven_three_m2_c0_u1_part8.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part8,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part8_row_0,light_eleven_three_m2_c0_u1_part8_row_1,light_eleven_three_m2_c0_u1_part8_row_2,light_eleven_three_m2_c0_u1_part8_row_3,light_eleven_three_m2_c0_u1_part8_row_4,light_eleven_three_m2_c0_u1_part8_row_5,light_eleven_three_m2_c0_u1_part8_row_6,light_eleven_three_m2_c0_u1_part8_row_7,light_eleven_three_m2_c0_u1_part8_row_8,light_eleven_three_m2_c0_u1_part8_row_9,light_eleven_three_m2_c0_u1_part8_row_10,light_eleven_three_m2_c0_u1_part8_row_11,light_eleven_three_m2_c0_u1_part8_row_12,light_eleven_three_m2_c0_u1_part8_row_13,light_eleven_three_m2_c0_u1_part8_row_14,light_eleven_three_m2_c0_u1_part8_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part8_checked
end Erdos151.Order67.RankTwelveSupport
