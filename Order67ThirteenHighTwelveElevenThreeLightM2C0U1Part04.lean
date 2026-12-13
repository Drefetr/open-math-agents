import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part4 : List (Nat × Nat) := [
  (253097157953536, 67),
  (253097157954560, 67),
  (253100344543232, 4),
  (253100378097664, 4),
  (253100379146240, 4),
  (253100379179008, 4),
  (253100379180032, 630),
  (253100478760960, 4),
  (253100479809536, 67),
  (253100479842304, 67),
  (253100479843328, 67),
  (253100482955264, 4),
  (253100482988032, 647),
  (253100482989056, 630),
  (253100483086336, 67),
  (253100483087360, 630)]

private theorem light_eleven_three_m2_c0_u1_part4_row_0 : elevenReplayComputation 2 3 0 1 253097157953536 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_1 : elevenReplayComputation 2 3 0 1 253097157954560 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_2 : elevenReplayComputation 2 3 0 1 253100344543232 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_3 : elevenReplayComputation 2 3 0 1 253100378097664 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_4 : elevenReplayComputation 2 3 0 1 253100379146240 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_5 : elevenReplayComputation 2 3 0 1 253100379179008 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_6 : elevenReplayComputation 2 3 0 1 253100379180032 630 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_7 : elevenReplayComputation 2 3 0 1 253100478760960 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_8 : elevenReplayComputation 2 3 0 1 253100479809536 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_9 : elevenReplayComputation 2 3 0 1 253100479842304 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_10 : elevenReplayComputation 2 3 0 1 253100479843328 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_11 : elevenReplayComputation 2 3 0 1 253100482955264 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_12 : elevenReplayComputation 2 3 0 1 253100482988032 647 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_13 : elevenReplayComputation 2 3 0 1 253100482989056 630 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_14 : elevenReplayComputation 2 3 0 1 253100483086336 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part4_row_15 : elevenReplayComputation 2 3 0 1 253100483087360 630 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part4_checked : light_eleven_three_m2_c0_u1_part4.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part4,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part4_row_0,light_eleven_three_m2_c0_u1_part4_row_1,light_eleven_three_m2_c0_u1_part4_row_2,light_eleven_three_m2_c0_u1_part4_row_3,light_eleven_three_m2_c0_u1_part4_row_4,light_eleven_three_m2_c0_u1_part4_row_5,light_eleven_three_m2_c0_u1_part4_row_6,light_eleven_three_m2_c0_u1_part4_row_7,light_eleven_three_m2_c0_u1_part4_row_8,light_eleven_three_m2_c0_u1_part4_row_9,light_eleven_three_m2_c0_u1_part4_row_10,light_eleven_three_m2_c0_u1_part4_row_11,light_eleven_three_m2_c0_u1_part4_row_12,light_eleven_three_m2_c0_u1_part4_row_13,light_eleven_three_m2_c0_u1_part4_row_14,light_eleven_three_m2_c0_u1_part4_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part4_checked
end Erdos151.Order67.RankTwelveSupport
