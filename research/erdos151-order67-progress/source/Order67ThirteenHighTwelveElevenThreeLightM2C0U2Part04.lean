import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part4 : List (Nat × Nat) := [
  (253099374710784, 903),
  (253099374711808, 886),
  (253100413816832, 4),
  (253100447371264, 4),
  (253100448419840, 4),
  (253100448452608, 4),
  (253100448453632, 886),
  (253100480925696, 4),
  (253100481974272, 920),
  (253100482007040, 903),
  (253100482008064, 886),
  (253100483022848, 4),
  (253100483055616, 903),
  (253100483056640, 886),
  (253100483088384, 55),
  (253100483089408, 886)]

private theorem light_eleven_three_m2_c0_u2_part4_row_0 : elevenReplayComputation 2 3 0 2 253099374710784 903 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_1 : elevenReplayComputation 2 3 0 2 253099374711808 886 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_2 : elevenReplayComputation 2 3 0 2 253100413816832 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_3 : elevenReplayComputation 2 3 0 2 253100447371264 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_4 : elevenReplayComputation 2 3 0 2 253100448419840 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_5 : elevenReplayComputation 2 3 0 2 253100448452608 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_6 : elevenReplayComputation 2 3 0 2 253100448453632 886 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_7 : elevenReplayComputation 2 3 0 2 253100480925696 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_8 : elevenReplayComputation 2 3 0 2 253100481974272 920 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_9 : elevenReplayComputation 2 3 0 2 253100482007040 903 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_10 : elevenReplayComputation 2 3 0 2 253100482008064 886 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_11 : elevenReplayComputation 2 3 0 2 253100483022848 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_12 : elevenReplayComputation 2 3 0 2 253100483055616 903 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_13 : elevenReplayComputation 2 3 0 2 253100483056640 886 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_14 : elevenReplayComputation 2 3 0 2 253100483088384 55 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part4_row_15 : elevenReplayComputation 2 3 0 2 253100483089408 886 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part4_checked : light_eleven_three_m2_c0_u2_part4.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part4,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part4_row_0,light_eleven_three_m2_c0_u2_part4_row_1,light_eleven_three_m2_c0_u2_part4_row_2,light_eleven_three_m2_c0_u2_part4_row_3,light_eleven_three_m2_c0_u2_part4_row_4,light_eleven_three_m2_c0_u2_part4_row_5,light_eleven_three_m2_c0_u2_part4_row_6,light_eleven_three_m2_c0_u2_part4_row_7,light_eleven_three_m2_c0_u2_part4_row_8,light_eleven_three_m2_c0_u2_part4_row_9,light_eleven_three_m2_c0_u2_part4_row_10,light_eleven_three_m2_c0_u2_part4_row_11,light_eleven_three_m2_c0_u2_part4_row_12,light_eleven_three_m2_c0_u2_part4_row_13,light_eleven_three_m2_c0_u2_part4_row_14,light_eleven_three_m2_c0_u2_part4_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part4_checked
end Erdos151.Order67.RankTwelveSupport
