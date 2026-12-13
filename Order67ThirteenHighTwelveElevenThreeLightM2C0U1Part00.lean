import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part0 : List (Nat × Nat) := [
  (72638703667200, 2),
  (107823075756032, 2),
  (108922587383808, 4),
  (108956947122176, 4),
  (108958020864000, 4),
  (108958054418432, 4),
  (108958055467008, 4),
  (108958055499776, 39),
  (108958055500800, 38),
  (213376192022528, 2),
  (214475703650304, 4),
  (214510063388672, 4),
  (214511137130496, 4),
  (214511170684928, 4),
  (214511171733504, 664),
  (214511171766272, 647)]

private theorem light_eleven_three_m2_c0_u1_part0_row_0 : elevenReplayComputation 2 3 0 1 72638703667200 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_1 : elevenReplayComputation 2 3 0 1 107823075756032 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_2 : elevenReplayComputation 2 3 0 1 108922587383808 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_3 : elevenReplayComputation 2 3 0 1 108956947122176 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_4 : elevenReplayComputation 2 3 0 1 108958020864000 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_5 : elevenReplayComputation 2 3 0 1 108958054418432 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_6 : elevenReplayComputation 2 3 0 1 108958055467008 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_7 : elevenReplayComputation 2 3 0 1 108958055499776 39 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_8 : elevenReplayComputation 2 3 0 1 108958055500800 38 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_9 : elevenReplayComputation 2 3 0 1 213376192022528 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_10 : elevenReplayComputation 2 3 0 1 214475703650304 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_11 : elevenReplayComputation 2 3 0 1 214510063388672 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_12 : elevenReplayComputation 2 3 0 1 214511137130496 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_13 : elevenReplayComputation 2 3 0 1 214511170684928 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_14 : elevenReplayComputation 2 3 0 1 214511171733504 664 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part0_row_15 : elevenReplayComputation 2 3 0 1 214511171766272 647 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part0_checked : light_eleven_three_m2_c0_u1_part0.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part0,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part0_row_0,light_eleven_three_m2_c0_u1_part0_row_1,light_eleven_three_m2_c0_u1_part0_row_2,light_eleven_three_m2_c0_u1_part0_row_3,light_eleven_three_m2_c0_u1_part0_row_4,light_eleven_three_m2_c0_u1_part0_row_5,light_eleven_three_m2_c0_u1_part0_row_6,light_eleven_three_m2_c0_u1_part0_row_7,light_eleven_three_m2_c0_u1_part0_row_8,light_eleven_three_m2_c0_u1_part0_row_9,light_eleven_three_m2_c0_u1_part0_row_10,light_eleven_three_m2_c0_u1_part0_row_11,light_eleven_three_m2_c0_u1_part0_row_12,light_eleven_three_m2_c0_u1_part0_row_13,light_eleven_three_m2_c0_u1_part0_row_14,light_eleven_three_m2_c0_u1_part0_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part0_checked
end Erdos151.Order67.RankTwelveSupport
