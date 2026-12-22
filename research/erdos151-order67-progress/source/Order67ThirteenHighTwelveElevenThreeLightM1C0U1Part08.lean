import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part8 : List (Nat × Nat) := [
  (254199994616896, 4),
  (254199994616928, 4),
  (254199994714176, 67),
  (254199994715200, 67),
  (254199994715232, 67),
  (254199994718272, 67),
  (254199994718304, 67),
  (254199994718400, 613),
  (254229920942144, 4),
  (254230994683968, 4),
  (254231028238400, 4),
  (254231029286976, 4),
  (254231029319744, 39),
  (254231029320768, 38),
  (254231029320800, 37),
  (254234215909440, 4)]

private theorem light_eleven_three_m1_c0_u1_part8_row_0 : elevenReplayComputation 1 3 0 1 254199994616896 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_1 : elevenReplayComputation 1 3 0 1 254199994616928 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_2 : elevenReplayComputation 1 3 0 1 254199994714176 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_3 : elevenReplayComputation 1 3 0 1 254199994715200 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_4 : elevenReplayComputation 1 3 0 1 254199994715232 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_5 : elevenReplayComputation 1 3 0 1 254199994718272 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_6 : elevenReplayComputation 1 3 0 1 254199994718304 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_7 : elevenReplayComputation 1 3 0 1 254199994718400 613 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_8 : elevenReplayComputation 1 3 0 1 254229920942144 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_9 : elevenReplayComputation 1 3 0 1 254230994683968 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_10 : elevenReplayComputation 1 3 0 1 254231028238400 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_11 : elevenReplayComputation 1 3 0 1 254231029286976 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_12 : elevenReplayComputation 1 3 0 1 254231029319744 39 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_13 : elevenReplayComputation 1 3 0 1 254231029320768 38 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_14 : elevenReplayComputation 1 3 0 1 254231029320800 37 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part8_row_15 : elevenReplayComputation 1 3 0 1 254234215909440 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part8_checked : light_eleven_three_m1_c0_u1_part8.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part8,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part8_row_0,light_eleven_three_m1_c0_u1_part8_row_1,light_eleven_three_m1_c0_u1_part8_row_2,light_eleven_three_m1_c0_u1_part8_row_3,light_eleven_three_m1_c0_u1_part8_row_4,light_eleven_three_m1_c0_u1_part8_row_5,light_eleven_three_m1_c0_u1_part8_row_6,light_eleven_three_m1_c0_u1_part8_row_7,light_eleven_three_m1_c0_u1_part8_row_8,light_eleven_three_m1_c0_u1_part8_row_9,light_eleven_three_m1_c0_u1_part8_row_10,light_eleven_three_m1_c0_u1_part8_row_11,light_eleven_three_m1_c0_u1_part8_row_12,light_eleven_three_m1_c0_u1_part8_row_13,light_eleven_three_m1_c0_u1_part8_row_14,light_eleven_three_m1_c0_u1_part8_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part8_checked
end Erdos151.Order67.RankTwelveSupport
