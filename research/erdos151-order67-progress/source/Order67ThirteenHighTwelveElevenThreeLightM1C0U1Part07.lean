import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part7 : List (Nat × Nat) := [
  (254196669581376, 4),
  (254196669582400, 630),
  (254196669582432, 613),
  (254199856171072, 4),
  (254199889725504, 4),
  (254199890774080, 4),
  (254199890806848, 4),
  (254199890807872, 4),
  (254199890807904, 613),
  (254199990388800, 4),
  (254199991437376, 4),
  (254199991470144, 4),
  (254199991471168, 4),
  (254199991471200, 4),
  (254199994583104, 4),
  (254199994615872, 4)]

private theorem light_eleven_three_m1_c0_u1_part7_row_0 : elevenReplayComputation 1 3 0 1 254196669581376 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_1 : elevenReplayComputation 1 3 0 1 254196669582400 630 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_2 : elevenReplayComputation 1 3 0 1 254196669582432 613 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_3 : elevenReplayComputation 1 3 0 1 254199856171072 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_4 : elevenReplayComputation 1 3 0 1 254199889725504 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_5 : elevenReplayComputation 1 3 0 1 254199890774080 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_6 : elevenReplayComputation 1 3 0 1 254199890806848 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_7 : elevenReplayComputation 1 3 0 1 254199890807872 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_8 : elevenReplayComputation 1 3 0 1 254199890807904 613 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_9 : elevenReplayComputation 1 3 0 1 254199990388800 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_10 : elevenReplayComputation 1 3 0 1 254199991437376 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_11 : elevenReplayComputation 1 3 0 1 254199991470144 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_12 : elevenReplayComputation 1 3 0 1 254199991471168 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_13 : elevenReplayComputation 1 3 0 1 254199991471200 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_14 : elevenReplayComputation 1 3 0 1 254199994583104 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part7_row_15 : elevenReplayComputation 1 3 0 1 254199994615872 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part7_checked : light_eleven_three_m1_c0_u1_part7.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part7,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part7_row_0,light_eleven_three_m1_c0_u1_part7_row_1,light_eleven_three_m1_c0_u1_part7_row_2,light_eleven_three_m1_c0_u1_part7_row_3,light_eleven_three_m1_c0_u1_part7_row_4,light_eleven_three_m1_c0_u1_part7_row_5,light_eleven_three_m1_c0_u1_part7_row_6,light_eleven_three_m1_c0_u1_part7_row_7,light_eleven_three_m1_c0_u1_part7_row_8,light_eleven_three_m1_c0_u1_part7_row_9,light_eleven_three_m1_c0_u1_part7_row_10,light_eleven_three_m1_c0_u1_part7_row_11,light_eleven_three_m1_c0_u1_part7_row_12,light_eleven_three_m1_c0_u1_part7_row_13,light_eleven_three_m1_c0_u1_part7_row_14,light_eleven_three_m1_c0_u1_part7_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part7_checked
end Erdos151.Order67.RankTwelveSupport
