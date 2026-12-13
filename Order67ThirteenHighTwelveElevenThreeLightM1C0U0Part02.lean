import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part2 : List (Nat × Nat) := [
  (181594542410784, 4),
  (181594542410848, 4),
  (181596620620832, 4),
  (181596687729696, 4),
  (181596689826848, 4),
  (181596689892384, 4),
  (181596689894432, 4),
  (181596689894496, 4),
  (181596754838560, 4),
  (181596756935712, 4),
  (181596757001248, 4),
  (181596757003296, 4),
  (181596757003360, 4),
  (181596759032864, 4),
  (181596759098400, 4),
  (181596759100448, 4)]

private theorem light_eleven_three_m1_c0_u0_part2_row_0 : elevenReplayComputation 1 3 0 0 181594542410784 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_1 : elevenReplayComputation 1 3 0 0 181594542410848 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_2 : elevenReplayComputation 1 3 0 0 181596620620832 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_3 : elevenReplayComputation 1 3 0 0 181596687729696 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_4 : elevenReplayComputation 1 3 0 0 181596689826848 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_5 : elevenReplayComputation 1 3 0 0 181596689892384 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_6 : elevenReplayComputation 1 3 0 0 181596689894432 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_7 : elevenReplayComputation 1 3 0 0 181596689894496 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_8 : elevenReplayComputation 1 3 0 0 181596754838560 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_9 : elevenReplayComputation 1 3 0 0 181596756935712 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_10 : elevenReplayComputation 1 3 0 0 181596757001248 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_11 : elevenReplayComputation 1 3 0 0 181596757003296 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_12 : elevenReplayComputation 1 3 0 0 181596757003360 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_13 : elevenReplayComputation 1 3 0 0 181596759032864 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_14 : elevenReplayComputation 1 3 0 0 181596759098400 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part2_row_15 : elevenReplayComputation 1 3 0 0 181596759100448 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part2_checked : light_eleven_three_m1_c0_u0_part2.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part2,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part2_row_0,light_eleven_three_m1_c0_u0_part2_row_1,light_eleven_three_m1_c0_u0_part2_row_2,light_eleven_three_m1_c0_u0_part2_row_3,light_eleven_three_m1_c0_u0_part2_row_4,light_eleven_three_m1_c0_u0_part2_row_5,light_eleven_three_m1_c0_u0_part2_row_6,light_eleven_three_m1_c0_u0_part2_row_7,light_eleven_three_m1_c0_u0_part2_row_8,light_eleven_three_m1_c0_u0_part2_row_9,light_eleven_three_m1_c0_u0_part2_row_10,light_eleven_three_m1_c0_u0_part2_row_11,light_eleven_three_m1_c0_u0_part2_row_12,light_eleven_three_m1_c0_u0_part2_row_13,light_eleven_three_m1_c0_u0_part2_row_14,light_eleven_three_m1_c0_u0_part2_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part2_checked
end Erdos151.Order67.RankTwelveSupport
