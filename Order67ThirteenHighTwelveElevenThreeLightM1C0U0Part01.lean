import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part1 : List (Nat × Nat) := [
  (179326799676448, 4),
  (179326799678496, 66),
  (179326799678560, 5989),
  (181454886700064, 4),
  (181523606176800, 4),
  (181525753660448, 4),
  (181525820769312, 4),
  (181525822866464, 4),
  (181525822932000, 4),
  (181525822934048, 4),
  (181525822934112, 66),
  (181592325653536, 4),
  (181594473137184, 4),
  (181594540246048, 4),
  (181594542343200, 4),
  (181594542408736, 4)]

private theorem light_eleven_three_m1_c0_u0_part1_row_0 : elevenReplayComputation 1 3 0 0 179326799676448 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_1 : elevenReplayComputation 1 3 0 0 179326799678496 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_2 : elevenReplayComputation 1 3 0 0 179326799678560 5989 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_3 : elevenReplayComputation 1 3 0 0 181454886700064 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_4 : elevenReplayComputation 1 3 0 0 181523606176800 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_5 : elevenReplayComputation 1 3 0 0 181525753660448 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_6 : elevenReplayComputation 1 3 0 0 181525820769312 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_7 : elevenReplayComputation 1 3 0 0 181525822866464 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_8 : elevenReplayComputation 1 3 0 0 181525822932000 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_9 : elevenReplayComputation 1 3 0 0 181525822934048 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_10 : elevenReplayComputation 1 3 0 0 181525822934112 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_11 : elevenReplayComputation 1 3 0 0 181592325653536 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_12 : elevenReplayComputation 1 3 0 0 181594473137184 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_13 : elevenReplayComputation 1 3 0 0 181594540246048 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_14 : elevenReplayComputation 1 3 0 0 181594542343200 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part1_row_15 : elevenReplayComputation 1 3 0 0 181594542408736 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part1_checked : light_eleven_three_m1_c0_u0_part1.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part1,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part1_row_0,light_eleven_three_m1_c0_u0_part1_row_1,light_eleven_three_m1_c0_u0_part1_row_2,light_eleven_three_m1_c0_u0_part1_row_3,light_eleven_three_m1_c0_u0_part1_row_4,light_eleven_three_m1_c0_u0_part1_row_5,light_eleven_three_m1_c0_u0_part1_row_6,light_eleven_three_m1_c0_u0_part1_row_7,light_eleven_three_m1_c0_u0_part1_row_8,light_eleven_three_m1_c0_u0_part1_row_9,light_eleven_three_m1_c0_u0_part1_row_10,light_eleven_three_m1_c0_u0_part1_row_11,light_eleven_three_m1_c0_u0_part1_row_12,light_eleven_three_m1_c0_u0_part1_row_13,light_eleven_three_m1_c0_u0_part1_row_14,light_eleven_three_m1_c0_u0_part1_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part1_checked
end Erdos151.Order67.RankTwelveSupport
