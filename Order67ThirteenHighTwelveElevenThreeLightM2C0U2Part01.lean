import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part1 : List (Nat × Nat) := [
  (216781131256832, 886),
  (217845174767616, 4),
  (217879534505984, 4),
  (217880608247808, 15546),
  (217880641802240, 15273),
  (217880642850816, 15000),
  (217880642883584, 14727),
  (217880642884608, 14454),
  (217913894244352, 4),
  (217914967986176, 4),
  (217915001540608, 15273),
  (217915002589184, 15000),
  (217915002621952, 14727),
  (217915002622976, 14454),
  (217916041728000, 4),
  (217916075282432, 4)]

private theorem light_eleven_three_m2_c0_u2_part1_row_0 : elevenReplayComputation 2 3 0 2 216781131256832 886 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_1 : elevenReplayComputation 2 3 0 2 217845174767616 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_2 : elevenReplayComputation 2 3 0 2 217879534505984 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_3 : elevenReplayComputation 2 3 0 2 217880608247808 15546 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_4 : elevenReplayComputation 2 3 0 2 217880641802240 15273 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_5 : elevenReplayComputation 2 3 0 2 217880642850816 15000 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_6 : elevenReplayComputation 2 3 0 2 217880642883584 14727 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_7 : elevenReplayComputation 2 3 0 2 217880642884608 14454 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_8 : elevenReplayComputation 2 3 0 2 217913894244352 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_9 : elevenReplayComputation 2 3 0 2 217914967986176 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_10 : elevenReplayComputation 2 3 0 2 217915001540608 15273 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_11 : elevenReplayComputation 2 3 0 2 217915002589184 15000 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_12 : elevenReplayComputation 2 3 0 2 217915002621952 14727 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_13 : elevenReplayComputation 2 3 0 2 217915002622976 14454 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_14 : elevenReplayComputation 2 3 0 2 217916041728000 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part1_row_15 : elevenReplayComputation 2 3 0 2 217916075282432 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part1_checked : light_eleven_three_m2_c0_u2_part1.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part1,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part1_row_0,light_eleven_three_m2_c0_u2_part1_row_1,light_eleven_three_m2_c0_u2_part1_row_2,light_eleven_three_m2_c0_u2_part1_row_3,light_eleven_three_m2_c0_u2_part1_row_4,light_eleven_three_m2_c0_u2_part1_row_5,light_eleven_three_m2_c0_u2_part1_row_6,light_eleven_three_m2_c0_u2_part1_row_7,light_eleven_three_m2_c0_u2_part1_row_8,light_eleven_three_m2_c0_u2_part1_row_9,light_eleven_three_m2_c0_u2_part1_row_10,light_eleven_three_m2_c0_u2_part1_row_11,light_eleven_three_m2_c0_u2_part1_row_12,light_eleven_three_m2_c0_u2_part1_row_13,light_eleven_three_m2_c0_u2_part1_row_14,light_eleven_three_m2_c0_u2_part1_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part1_checked
end Erdos151.Order67.RankTwelveSupport
