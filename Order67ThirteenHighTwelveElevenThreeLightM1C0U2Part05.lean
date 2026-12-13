import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part5 : List (Nat × Nat) := [
  (253100447371392, 4),
  (253100448419968, 4),
  (253100448452736, 4),
  (253100448453760, 4),
  (253100448453792, 4),
  (253100480925824, 4),
  (253100481974400, 4),
  (253100482007168, 4),
  (253100482008192, 4),
  (253100482008224, 4),
  (253100483022976, 4),
  (253100483055744, 4),
  (253100483056768, 4),
  (253100483056800, 4),
  (253100483088512, 903),
  (253100483089536, 14454)]

private theorem light_eleven_three_m1_c0_u2_part5_row_0 : elevenReplayComputation 1 3 0 2 253100447371392 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_1 : elevenReplayComputation 1 3 0 2 253100448419968 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_2 : elevenReplayComputation 1 3 0 2 253100448452736 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_3 : elevenReplayComputation 1 3 0 2 253100448453760 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_4 : elevenReplayComputation 1 3 0 2 253100448453792 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_5 : elevenReplayComputation 1 3 0 2 253100480925824 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_6 : elevenReplayComputation 1 3 0 2 253100481974400 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_7 : elevenReplayComputation 1 3 0 2 253100482007168 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_8 : elevenReplayComputation 1 3 0 2 253100482008192 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_9 : elevenReplayComputation 1 3 0 2 253100482008224 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_10 : elevenReplayComputation 1 3 0 2 253100483022976 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_11 : elevenReplayComputation 1 3 0 2 253100483055744 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_12 : elevenReplayComputation 1 3 0 2 253100483056768 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_13 : elevenReplayComputation 1 3 0 2 253100483056800 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_14 : elevenReplayComputation 1 3 0 2 253100483088512 903 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part5_row_15 : elevenReplayComputation 1 3 0 2 253100483089536 14454 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part5_checked : light_eleven_three_m1_c0_u2_part5.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part5,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part5_row_0,light_eleven_three_m1_c0_u2_part5_row_1,light_eleven_three_m1_c0_u2_part5_row_2,light_eleven_three_m1_c0_u2_part5_row_3,light_eleven_three_m1_c0_u2_part5_row_4,light_eleven_three_m1_c0_u2_part5_row_5,light_eleven_three_m1_c0_u2_part5_row_6,light_eleven_three_m1_c0_u2_part5_row_7,light_eleven_three_m1_c0_u2_part5_row_8,light_eleven_three_m1_c0_u2_part5_row_9,light_eleven_three_m1_c0_u2_part5_row_10,light_eleven_three_m1_c0_u2_part5_row_11,light_eleven_three_m1_c0_u2_part5_row_12,light_eleven_three_m1_c0_u2_part5_row_13,light_eleven_three_m1_c0_u2_part5_row_14,light_eleven_three_m1_c0_u2_part5_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part5_checked
end Erdos151.Order67.RankTwelveSupport
