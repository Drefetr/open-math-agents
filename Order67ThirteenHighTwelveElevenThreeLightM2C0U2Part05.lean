import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part5 : List (Nat × Nat) := [
  (253100483090432, 54),
  (254129058484224, 4),
  (254163418222592, 4),
  (254164491964416, 4),
  (254164525518848, 4),
  (254164526567424, 4),
  (254164526600192, 55),
  (254164526601216, 54),
  (254197777960960, 4),
  (254198851702784, 4),
  (254198885257216, 4),
  (254198886305792, 4),
  (254198886338560, 4),
  (254198886339584, 54),
  (254199925444608, 4),
  (254199958999040, 4)]

private theorem light_eleven_three_m2_c0_u2_part5_row_0 : elevenReplayComputation 2 3 0 2 253100483090432 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_1 : elevenReplayComputation 2 3 0 2 254129058484224 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_2 : elevenReplayComputation 2 3 0 2 254163418222592 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_3 : elevenReplayComputation 2 3 0 2 254164491964416 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_4 : elevenReplayComputation 2 3 0 2 254164525518848 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_5 : elevenReplayComputation 2 3 0 2 254164526567424 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_6 : elevenReplayComputation 2 3 0 2 254164526600192 55 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_7 : elevenReplayComputation 2 3 0 2 254164526601216 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_8 : elevenReplayComputation 2 3 0 2 254197777960960 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_9 : elevenReplayComputation 2 3 0 2 254198851702784 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_10 : elevenReplayComputation 2 3 0 2 254198885257216 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_11 : elevenReplayComputation 2 3 0 2 254198886305792 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_12 : elevenReplayComputation 2 3 0 2 254198886338560 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_13 : elevenReplayComputation 2 3 0 2 254198886339584 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_14 : elevenReplayComputation 2 3 0 2 254199925444608 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part5_row_15 : elevenReplayComputation 2 3 0 2 254199958999040 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part5_checked : light_eleven_three_m2_c0_u2_part5.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part5,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part5_row_0,light_eleven_three_m2_c0_u2_part5_row_1,light_eleven_three_m2_c0_u2_part5_row_2,light_eleven_three_m2_c0_u2_part5_row_3,light_eleven_three_m2_c0_u2_part5_row_4,light_eleven_three_m2_c0_u2_part5_row_5,light_eleven_three_m2_c0_u2_part5_row_6,light_eleven_three_m2_c0_u2_part5_row_7,light_eleven_three_m2_c0_u2_part5_row_8,light_eleven_three_m2_c0_u2_part5_row_9,light_eleven_three_m2_c0_u2_part5_row_10,light_eleven_three_m2_c0_u2_part5_row_11,light_eleven_three_m2_c0_u2_part5_row_12,light_eleven_three_m2_c0_u2_part5_row_13,light_eleven_three_m2_c0_u2_part5_row_14,light_eleven_three_m2_c0_u2_part5_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part5_checked
end Erdos151.Order67.RankTwelveSupport
