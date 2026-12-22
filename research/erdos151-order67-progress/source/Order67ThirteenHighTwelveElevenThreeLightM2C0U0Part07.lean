import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u0_part7 : List (Nat × Nat) := [
  (254231029253120, 1),
  (254231029318656, 1),
  (254231029320704, 1),
  (254233107530752, 1),
  (254233174639616, 1),
  (254233176736768, 1),
  (254233176802304, 1),
  (254233176804352, 1),
  (254233241748480, 1),
  (254233243845632, 1),
  (254233243911168, 1),
  (254233243913216, 1),
  (254233245942784, 1),
  (254233246008320, 1),
  (254233246010368, 1),
  (254233246073856, 1)]

private theorem light_eleven_three_m2_c0_u0_part7_row_0 : elevenReplayComputation 2 3 0 0 254231029253120 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_1 : elevenReplayComputation 2 3 0 0 254231029318656 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_2 : elevenReplayComputation 2 3 0 0 254231029320704 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_3 : elevenReplayComputation 2 3 0 0 254233107530752 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_4 : elevenReplayComputation 2 3 0 0 254233174639616 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_5 : elevenReplayComputation 2 3 0 0 254233176736768 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_6 : elevenReplayComputation 2 3 0 0 254233176802304 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_7 : elevenReplayComputation 2 3 0 0 254233176804352 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_8 : elevenReplayComputation 2 3 0 0 254233241748480 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_9 : elevenReplayComputation 2 3 0 0 254233243845632 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_10 : elevenReplayComputation 2 3 0 0 254233243911168 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_11 : elevenReplayComputation 2 3 0 0 254233243913216 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_12 : elevenReplayComputation 2 3 0 0 254233245942784 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_13 : elevenReplayComputation 2 3 0 0 254233246008320 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_14 : elevenReplayComputation 2 3 0 0 254233246010368 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part7_row_15 : elevenReplayComputation 2 3 0 0 254233246073856 1 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u0_part7_checked : light_eleven_three_m2_c0_u0_part7.all (fun z => elevenReplayComputation 2 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u0_part7,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u0_part7_row_0,light_eleven_three_m2_c0_u0_part7_row_1,light_eleven_three_m2_c0_u0_part7_row_2,light_eleven_three_m2_c0_u0_part7_row_3,light_eleven_three_m2_c0_u0_part7_row_4,light_eleven_three_m2_c0_u0_part7_row_5,light_eleven_three_m2_c0_u0_part7_row_6,light_eleven_three_m2_c0_u0_part7_row_7,light_eleven_three_m2_c0_u0_part7_row_8,light_eleven_three_m2_c0_u0_part7_row_9,light_eleven_three_m2_c0_u0_part7_row_10,light_eleven_three_m2_c0_u0_part7_row_11,light_eleven_three_m2_c0_u0_part7_row_12,light_eleven_three_m2_c0_u0_part7_row_13,light_eleven_three_m2_c0_u0_part7_row_14,light_eleven_three_m2_c0_u0_part7_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u0_part7_checked
end Erdos151.Order67.RankTwelveSupport
