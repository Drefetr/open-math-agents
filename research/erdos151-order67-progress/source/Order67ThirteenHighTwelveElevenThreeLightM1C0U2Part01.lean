import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part1 : List (Nat × Nat) := [
  (216781131255936, 4),
  (216781131256960, 14454),
  (216781131256992, 14181),
  (217845174767744, 4),
  (217879534506112, 4),
  (217880608247936, 4),
  (217880641802368, 4),
  (217880642850944, 4),
  (217880642883712, 4),
  (217880642884736, 4),
  (217880642884768, 65),
  (217913894244480, 4),
  (217914967986304, 4),
  (217915001540736, 4),
  (217915002589312, 4),
  (217915002622080, 4)]

private theorem light_eleven_three_m1_c0_u2_part1_row_0 : elevenReplayComputation 1 3 0 2 216781131255936 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_1 : elevenReplayComputation 1 3 0 2 216781131256960 14454 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_2 : elevenReplayComputation 1 3 0 2 216781131256992 14181 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_3 : elevenReplayComputation 1 3 0 2 217845174767744 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_4 : elevenReplayComputation 1 3 0 2 217879534506112 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_5 : elevenReplayComputation 1 3 0 2 217880608247936 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_6 : elevenReplayComputation 1 3 0 2 217880641802368 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_7 : elevenReplayComputation 1 3 0 2 217880642850944 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_8 : elevenReplayComputation 1 3 0 2 217880642883712 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_9 : elevenReplayComputation 1 3 0 2 217880642884736 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_10 : elevenReplayComputation 1 3 0 2 217880642884768 65 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_11 : elevenReplayComputation 1 3 0 2 217913894244480 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_12 : elevenReplayComputation 1 3 0 2 217914967986304 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_13 : elevenReplayComputation 1 3 0 2 217915001540736 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_14 : elevenReplayComputation 1 3 0 2 217915002589312 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part1_row_15 : elevenReplayComputation 1 3 0 2 217915002622080 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part1_checked : light_eleven_three_m1_c0_u2_part1.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part1,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part1_row_0,light_eleven_three_m1_c0_u2_part1_row_1,light_eleven_three_m1_c0_u2_part1_row_2,light_eleven_three_m1_c0_u2_part1_row_3,light_eleven_three_m1_c0_u2_part1_row_4,light_eleven_three_m1_c0_u2_part1_row_5,light_eleven_three_m1_c0_u2_part1_row_6,light_eleven_three_m1_c0_u2_part1_row_7,light_eleven_three_m1_c0_u2_part1_row_8,light_eleven_three_m1_c0_u2_part1_row_9,light_eleven_three_m1_c0_u2_part1_row_10,light_eleven_three_m1_c0_u2_part1_row_11,light_eleven_three_m1_c0_u2_part1_row_12,light_eleven_three_m1_c0_u2_part1_row_13,light_eleven_three_m1_c0_u2_part1_row_14,light_eleven_three_m1_c0_u2_part1_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part1_checked
end Erdos151.Order67.RankTwelveSupport
