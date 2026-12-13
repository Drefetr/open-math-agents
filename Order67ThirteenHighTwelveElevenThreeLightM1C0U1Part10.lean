import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part10 : List (Nat × Nat) := [
  (254234354453600, 67),
  (254234354456640, 67),
  (254234354456672, 67),
  (254234354456768, 37),
  (254235289651264, 2),
  (254235323205696, 2),
  (254235324254272, 2),
  (254235324287040, 2),
  (254235324288064, 2),
  (254235324288096, 2),
  (254235423868992, 2),
  (254235424917568, 2),
  (254235424950336, 2),
  (254235424951360, 2),
  (254235424951392, 2),
  (254235428063296, 2)]

private theorem light_eleven_three_m1_c0_u1_part10_row_0 : elevenReplayComputation 1 3 0 1 254234354453600 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_1 : elevenReplayComputation 1 3 0 1 254234354456640 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_2 : elevenReplayComputation 1 3 0 1 254234354456672 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_3 : elevenReplayComputation 1 3 0 1 254234354456768 37 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_4 : elevenReplayComputation 1 3 0 1 254235289651264 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_5 : elevenReplayComputation 1 3 0 1 254235323205696 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_6 : elevenReplayComputation 1 3 0 1 254235324254272 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_7 : elevenReplayComputation 1 3 0 1 254235324287040 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_8 : elevenReplayComputation 1 3 0 1 254235324288064 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_9 : elevenReplayComputation 1 3 0 1 254235324288096 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_10 : elevenReplayComputation 1 3 0 1 254235423868992 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_11 : elevenReplayComputation 1 3 0 1 254235424917568 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_12 : elevenReplayComputation 1 3 0 1 254235424950336 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_13 : elevenReplayComputation 1 3 0 1 254235424951360 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_14 : elevenReplayComputation 1 3 0 1 254235424951392 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part10_row_15 : elevenReplayComputation 1 3 0 1 254235428063296 2 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part10_checked : light_eleven_three_m1_c0_u1_part10.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part10,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part10_row_0,light_eleven_three_m1_c0_u1_part10_row_1,light_eleven_three_m1_c0_u1_part10_row_2,light_eleven_three_m1_c0_u1_part10_row_3,light_eleven_three_m1_c0_u1_part10_row_4,light_eleven_three_m1_c0_u1_part10_row_5,light_eleven_three_m1_c0_u1_part10_row_6,light_eleven_three_m1_c0_u1_part10_row_7,light_eleven_three_m1_c0_u1_part10_row_8,light_eleven_three_m1_c0_u1_part10_row_9,light_eleven_three_m1_c0_u1_part10_row_10,light_eleven_three_m1_c0_u1_part10_row_11,light_eleven_three_m1_c0_u1_part10_row_12,light_eleven_three_m1_c0_u1_part10_row_13,light_eleven_three_m1_c0_u1_part10_row_14,light_eleven_three_m1_c0_u1_part10_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part10_checked
end Erdos151.Order67.RankTwelveSupport
