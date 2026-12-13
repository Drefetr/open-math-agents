import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part7 : List (Nat × Nat) := [
  (254162309841952, 4),
  (254162309844000, 66),
  (254162309844064, 66),
  (254164388054048, 4),
  (254164455162912, 4),
  (254164457260064, 4),
  (254164457325600, 4),
  (254164457327648, 4),
  (254164457327712, 66),
  (254164522271776, 4),
  (254164524368928, 4),
  (254164524434464, 4),
  (254164524436512, 4),
  (254164524436576, 4),
  (254164526466080, 4),
  (254164526531616, 4)]

private theorem light_eleven_three_m1_c0_u0_part7_row_0 : elevenReplayComputation 1 3 0 0 254162309841952 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_1 : elevenReplayComputation 1 3 0 0 254162309844000 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_2 : elevenReplayComputation 1 3 0 0 254162309844064 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_3 : elevenReplayComputation 1 3 0 0 254164388054048 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_4 : elevenReplayComputation 1 3 0 0 254164455162912 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_5 : elevenReplayComputation 1 3 0 0 254164457260064 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_6 : elevenReplayComputation 1 3 0 0 254164457325600 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_7 : elevenReplayComputation 1 3 0 0 254164457327648 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_8 : elevenReplayComputation 1 3 0 0 254164457327712 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_9 : elevenReplayComputation 1 3 0 0 254164522271776 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_10 : elevenReplayComputation 1 3 0 0 254164524368928 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_11 : elevenReplayComputation 1 3 0 0 254164524434464 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_12 : elevenReplayComputation 1 3 0 0 254164524436512 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_13 : elevenReplayComputation 1 3 0 0 254164524436576 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_14 : elevenReplayComputation 1 3 0 0 254164526466080 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part7_row_15 : elevenReplayComputation 1 3 0 0 254164526531616 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part7_checked : light_eleven_three_m1_c0_u0_part7.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part7,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part7_row_0,light_eleven_three_m1_c0_u0_part7_row_1,light_eleven_three_m1_c0_u0_part7_row_2,light_eleven_three_m1_c0_u0_part7_row_3,light_eleven_three_m1_c0_u0_part7_row_4,light_eleven_three_m1_c0_u0_part7_row_5,light_eleven_three_m1_c0_u0_part7_row_6,light_eleven_three_m1_c0_u0_part7_row_7,light_eleven_three_m1_c0_u0_part7_row_8,light_eleven_three_m1_c0_u0_part7_row_9,light_eleven_three_m1_c0_u0_part7_row_10,light_eleven_three_m1_c0_u0_part7_row_11,light_eleven_three_m1_c0_u0_part7_row_12,light_eleven_three_m1_c0_u0_part7_row_13,light_eleven_three_m1_c0_u0_part7_row_14,light_eleven_three_m1_c0_u0_part7_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part7_checked
end Erdos151.Order67.RankTwelveSupport
