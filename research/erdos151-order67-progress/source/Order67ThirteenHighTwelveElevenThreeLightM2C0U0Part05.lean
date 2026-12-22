import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u0_part5 : List (Nat × Nat) := [
  (251965503345664, 22),
  (254022654133248, 4),
  (254091373609984, 4),
  (254093521093632, 4),
  (254093588202496, 4),
  (254093590299648, 4),
  (254093590365184, 66),
  (254093590367232, 22),
  (254160093086720, 4),
  (254162240570368, 4),
  (254162307679232, 4),
  (254162309776384, 4),
  (254162309841920, 4),
  (254162309843968, 66),
  (254164388054016, 4),
  (254164455162880, 4)]

private theorem light_eleven_three_m2_c0_u0_part5_row_0 : elevenReplayComputation 2 3 0 0 251965503345664 22 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_1 : elevenReplayComputation 2 3 0 0 254022654133248 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_2 : elevenReplayComputation 2 3 0 0 254091373609984 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_3 : elevenReplayComputation 2 3 0 0 254093521093632 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_4 : elevenReplayComputation 2 3 0 0 254093588202496 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_5 : elevenReplayComputation 2 3 0 0 254093590299648 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_6 : elevenReplayComputation 2 3 0 0 254093590365184 66 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_7 : elevenReplayComputation 2 3 0 0 254093590367232 22 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_8 : elevenReplayComputation 2 3 0 0 254160093086720 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_9 : elevenReplayComputation 2 3 0 0 254162240570368 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_10 : elevenReplayComputation 2 3 0 0 254162307679232 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_11 : elevenReplayComputation 2 3 0 0 254162309776384 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_12 : elevenReplayComputation 2 3 0 0 254162309841920 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_13 : elevenReplayComputation 2 3 0 0 254162309843968 66 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_14 : elevenReplayComputation 2 3 0 0 254164388054016 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part5_row_15 : elevenReplayComputation 2 3 0 0 254164455162880 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u0_part5_checked : light_eleven_three_m2_c0_u0_part5.all (fun z => elevenReplayComputation 2 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u0_part5,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u0_part5_row_0,light_eleven_three_m2_c0_u0_part5_row_1,light_eleven_three_m2_c0_u0_part5_row_2,light_eleven_three_m2_c0_u0_part5_row_3,light_eleven_three_m2_c0_u0_part5_row_4,light_eleven_three_m2_c0_u0_part5_row_5,light_eleven_three_m2_c0_u0_part5_row_6,light_eleven_three_m2_c0_u0_part5_row_7,light_eleven_three_m2_c0_u0_part5_row_8,light_eleven_three_m2_c0_u0_part5_row_9,light_eleven_three_m2_c0_u0_part5_row_10,light_eleven_three_m2_c0_u0_part5_row_11,light_eleven_three_m2_c0_u0_part5_row_12,light_eleven_three_m2_c0_u0_part5_row_13,light_eleven_three_m2_c0_u0_part5_row_14,light_eleven_three_m2_c0_u0_part5_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u0_part5_checked
end Erdos151.Order67.RankTwelveSupport
