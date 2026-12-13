import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part6 : List (Nat × Nat) := [
  (254199890774016, 4),
  (254199890806784, 4),
  (254199890807808, 4),
  (254199990388736, 4),
  (254199991437312, 4),
  (254199991470080, 4),
  (254199991471104, 67),
  (254199994583040, 4),
  (254199994615808, 4),
  (254199994616832, 4),
  (254199994714112, 67),
  (254199994715136, 67),
  (254199994718208, 38),
  (254229920942080, 2),
  (254230994683904, 2),
  (254231028238336, 2)]

private theorem light_eleven_three_m2_c0_u1_part6_row_0 : elevenReplayComputation 2 3 0 1 254199890774016 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_1 : elevenReplayComputation 2 3 0 1 254199890806784 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_2 : elevenReplayComputation 2 3 0 1 254199890807808 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_3 : elevenReplayComputation 2 3 0 1 254199990388736 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_4 : elevenReplayComputation 2 3 0 1 254199991437312 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_5 : elevenReplayComputation 2 3 0 1 254199991470080 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_6 : elevenReplayComputation 2 3 0 1 254199991471104 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_7 : elevenReplayComputation 2 3 0 1 254199994583040 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_8 : elevenReplayComputation 2 3 0 1 254199994615808 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_9 : elevenReplayComputation 2 3 0 1 254199994616832 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_10 : elevenReplayComputation 2 3 0 1 254199994714112 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_11 : elevenReplayComputation 2 3 0 1 254199994715136 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_12 : elevenReplayComputation 2 3 0 1 254199994718208 38 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_13 : elevenReplayComputation 2 3 0 1 254229920942080 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_14 : elevenReplayComputation 2 3 0 1 254230994683904 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part6_row_15 : elevenReplayComputation 2 3 0 1 254231028238336 2 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part6_checked : light_eleven_three_m2_c0_u1_part6.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part6,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part6_row_0,light_eleven_three_m2_c0_u1_part6_row_1,light_eleven_three_m2_c0_u1_part6_row_2,light_eleven_three_m2_c0_u1_part6_row_3,light_eleven_three_m2_c0_u1_part6_row_4,light_eleven_three_m2_c0_u1_part6_row_5,light_eleven_three_m2_c0_u1_part6_row_6,light_eleven_three_m2_c0_u1_part6_row_7,light_eleven_three_m2_c0_u1_part6_row_8,light_eleven_three_m2_c0_u1_part6_row_9,light_eleven_three_m2_c0_u1_part6_row_10,light_eleven_three_m2_c0_u1_part6_row_11,light_eleven_three_m2_c0_u1_part6_row_12,light_eleven_three_m2_c0_u1_part6_row_13,light_eleven_three_m2_c0_u1_part6_row_14,light_eleven_three_m2_c0_u1_part6_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part6_checked
end Erdos151.Order67.RankTwelveSupport
