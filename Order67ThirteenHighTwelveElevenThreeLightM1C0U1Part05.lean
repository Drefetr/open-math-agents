import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part5 : List (Nat × Nat) := [
  (253100378097728, 4),
  (253100379146304, 4),
  (253100379179072, 4),
  (253100379180096, 4),
  (253100379180128, 4),
  (253100478761024, 4),
  (253100479809600, 4),
  (253100479842368, 4),
  (253100479843392, 4),
  (253100479843424, 4),
  (253100482955328, 4),
  (253100482988096, 4),
  (253100482989120, 4),
  (253100482989152, 4),
  (253100483086400, 67),
  (253100483087424, 67)]

private theorem light_eleven_three_m1_c0_u1_part5_row_0 : elevenReplayComputation 1 3 0 1 253100378097728 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_1 : elevenReplayComputation 1 3 0 1 253100379146304 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_2 : elevenReplayComputation 1 3 0 1 253100379179072 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_3 : elevenReplayComputation 1 3 0 1 253100379180096 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_4 : elevenReplayComputation 1 3 0 1 253100379180128 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_5 : elevenReplayComputation 1 3 0 1 253100478761024 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_6 : elevenReplayComputation 1 3 0 1 253100479809600 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_7 : elevenReplayComputation 1 3 0 1 253100479842368 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_8 : elevenReplayComputation 1 3 0 1 253100479843392 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_9 : elevenReplayComputation 1 3 0 1 253100479843424 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_10 : elevenReplayComputation 1 3 0 1 253100482955328 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_11 : elevenReplayComputation 1 3 0 1 253100482988096 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_12 : elevenReplayComputation 1 3 0 1 253100482989120 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_13 : elevenReplayComputation 1 3 0 1 253100482989152 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_14 : elevenReplayComputation 1 3 0 1 253100483086400 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part5_row_15 : elevenReplayComputation 1 3 0 1 253100483087424 67 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part5_checked : light_eleven_three_m1_c0_u1_part5.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part5,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part5_row_0,light_eleven_three_m1_c0_u1_part5_row_1,light_eleven_three_m1_c0_u1_part5_row_2,light_eleven_three_m1_c0_u1_part5_row_3,light_eleven_three_m1_c0_u1_part5_row_4,light_eleven_three_m1_c0_u1_part5_row_5,light_eleven_three_m1_c0_u1_part5_row_6,light_eleven_three_m1_c0_u1_part5_row_7,light_eleven_three_m1_c0_u1_part5_row_8,light_eleven_three_m1_c0_u1_part5_row_9,light_eleven_three_m1_c0_u1_part5_row_10,light_eleven_three_m1_c0_u1_part5_row_11,light_eleven_three_m1_c0_u1_part5_row_12,light_eleven_three_m1_c0_u1_part5_row_13,light_eleven_three_m1_c0_u1_part5_row_14,light_eleven_three_m1_c0_u1_part5_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part5_checked
end Erdos151.Order67.RankTwelveSupport
