import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part9 : List (Nat × Nat) := [
  (254233174639648, 4),
  (254233176736800, 4),
  (254233176802336, 4),
  (254233176804384, 66),
  (254233176804448, 66),
  (254233241748512, 4),
  (254233243845664, 4),
  (254233243911200, 4),
  (254233243913248, 4),
  (254233243913312, 66),
  (254233245942816, 4),
  (254233246008352, 4),
  (254233246010400, 4),
  (254233246010464, 4),
  (254233246073888, 67),
  (254233246075936, 67)]

private theorem light_eleven_three_m1_c0_u0_part9_row_0 : elevenReplayComputation 1 3 0 0 254233174639648 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_1 : elevenReplayComputation 1 3 0 0 254233176736800 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_2 : elevenReplayComputation 1 3 0 0 254233176802336 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_3 : elevenReplayComputation 1 3 0 0 254233176804384 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_4 : elevenReplayComputation 1 3 0 0 254233176804448 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_5 : elevenReplayComputation 1 3 0 0 254233241748512 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_6 : elevenReplayComputation 1 3 0 0 254233243845664 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_7 : elevenReplayComputation 1 3 0 0 254233243911200 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_8 : elevenReplayComputation 1 3 0 0 254233243913248 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_9 : elevenReplayComputation 1 3 0 0 254233243913312 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_10 : elevenReplayComputation 1 3 0 0 254233245942816 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_11 : elevenReplayComputation 1 3 0 0 254233246008352 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_12 : elevenReplayComputation 1 3 0 0 254233246010400 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_13 : elevenReplayComputation 1 3 0 0 254233246010464 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_14 : elevenReplayComputation 1 3 0 0 254233246073888 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part9_row_15 : elevenReplayComputation 1 3 0 0 254233246075936 67 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part9_checked : light_eleven_three_m1_c0_u0_part9.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part9,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part9_row_0,light_eleven_three_m1_c0_u0_part9_row_1,light_eleven_three_m1_c0_u0_part9_row_2,light_eleven_three_m1_c0_u0_part9_row_3,light_eleven_three_m1_c0_u0_part9_row_4,light_eleven_three_m1_c0_u0_part9_row_5,light_eleven_three_m1_c0_u0_part9_row_6,light_eleven_three_m1_c0_u0_part9_row_7,light_eleven_three_m1_c0_u0_part9_row_8,light_eleven_three_m1_c0_u0_part9_row_9,light_eleven_three_m1_c0_u0_part9_row_10,light_eleven_three_m1_c0_u0_part9_row_11,light_eleven_three_m1_c0_u0_part9_row_12,light_eleven_three_m1_c0_u0_part9_row_13,light_eleven_three_m1_c0_u0_part9_row_14,light_eleven_three_m1_c0_u0_part9_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part9_checked
end Erdos151.Order67.RankTwelveSupport
