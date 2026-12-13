import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part2 : List (Nat × Nat) := [
  (217916076331008, 15000),
  (217916076363776, 14727),
  (217916076364800, 14454),
  (217916108836864, 4),
  (217916109885440, 920),
  (217916109918208, 14727),
  (217916109919232, 14454),
  (217916110934016, 4),
  (217916110966784, 903),
  (217916110967808, 14454),
  (217916110999552, 55),
  (217916111000576, 886),
  (217916111001600, 54),
  (250830523600896, 3),
  (251930035228672, 4),
  (251964394967040, 4)]

private theorem light_eleven_three_m2_c0_u2_part2_row_0 : elevenReplayComputation 2 3 0 2 217916076331008 15000 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_1 : elevenReplayComputation 2 3 0 2 217916076363776 14727 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_2 : elevenReplayComputation 2 3 0 2 217916076364800 14454 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_3 : elevenReplayComputation 2 3 0 2 217916108836864 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_4 : elevenReplayComputation 2 3 0 2 217916109885440 920 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_5 : elevenReplayComputation 2 3 0 2 217916109918208 14727 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_6 : elevenReplayComputation 2 3 0 2 217916109919232 14454 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_7 : elevenReplayComputation 2 3 0 2 217916110934016 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_8 : elevenReplayComputation 2 3 0 2 217916110966784 903 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_9 : elevenReplayComputation 2 3 0 2 217916110967808 14454 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_10 : elevenReplayComputation 2 3 0 2 217916110999552 55 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_11 : elevenReplayComputation 2 3 0 2 217916111000576 886 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_12 : elevenReplayComputation 2 3 0 2 217916111001600 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_13 : elevenReplayComputation 2 3 0 2 250830523600896 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_14 : elevenReplayComputation 2 3 0 2 251930035228672 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part2_row_15 : elevenReplayComputation 2 3 0 2 251964394967040 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part2_checked : light_eleven_three_m2_c0_u2_part2.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part2,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part2_row_0,light_eleven_three_m2_c0_u2_part2_row_1,light_eleven_three_m2_c0_u2_part2_row_2,light_eleven_three_m2_c0_u2_part2_row_3,light_eleven_three_m2_c0_u2_part2_row_4,light_eleven_three_m2_c0_u2_part2_row_5,light_eleven_three_m2_c0_u2_part2_row_6,light_eleven_three_m2_c0_u2_part2_row_7,light_eleven_three_m2_c0_u2_part2_row_8,light_eleven_three_m2_c0_u2_part2_row_9,light_eleven_three_m2_c0_u2_part2_row_10,light_eleven_three_m2_c0_u2_part2_row_11,light_eleven_three_m2_c0_u2_part2_row_12,light_eleven_three_m2_c0_u2_part2_row_13,light_eleven_three_m2_c0_u2_part2_row_14,light_eleven_three_m2_c0_u2_part2_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part2_checked
end Erdos151.Order67.RankTwelveSupport
