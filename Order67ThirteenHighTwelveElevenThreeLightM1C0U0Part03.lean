import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part3 : List (Nat × Nat) := [
  (181596759100512, 4),
  (181596759163936, 67),
  (181596759165984, 67),
  (181596759166048, 67),
  (181596759168032, 67),
  (181596759168096, 5989),
  (181596759168160, 5989),
  (247425584366624, 4),
  (249624607622176, 4),
  (249693327098912, 4),
  (249695474582560, 4),
  (249695541691424, 4),
  (249695543788576, 4),
  (249695543854112, 66),
  (249695543856160, 66),
  (249695543856224, 357)]

private theorem light_eleven_three_m1_c0_u0_part3_row_0 : elevenReplayComputation 1 3 0 0 181596759100512 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_1 : elevenReplayComputation 1 3 0 0 181596759163936 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_2 : elevenReplayComputation 1 3 0 0 181596759165984 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_3 : elevenReplayComputation 1 3 0 0 181596759166048 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_4 : elevenReplayComputation 1 3 0 0 181596759168032 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_5 : elevenReplayComputation 1 3 0 0 181596759168096 5989 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_6 : elevenReplayComputation 1 3 0 0 181596759168160 5989 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_7 : elevenReplayComputation 1 3 0 0 247425584366624 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_8 : elevenReplayComputation 1 3 0 0 249624607622176 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_9 : elevenReplayComputation 1 3 0 0 249693327098912 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_10 : elevenReplayComputation 1 3 0 0 249695474582560 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_11 : elevenReplayComputation 1 3 0 0 249695541691424 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_12 : elevenReplayComputation 1 3 0 0 249695543788576 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_13 : elevenReplayComputation 1 3 0 0 249695543854112 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_14 : elevenReplayComputation 1 3 0 0 249695543856160 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part3_row_15 : elevenReplayComputation 1 3 0 0 249695543856224 357 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part3_checked : light_eleven_three_m1_c0_u0_part3.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part3,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part3_row_0,light_eleven_three_m1_c0_u0_part3_row_1,light_eleven_three_m1_c0_u0_part3_row_2,light_eleven_three_m1_c0_u0_part3_row_3,light_eleven_three_m1_c0_u0_part3_row_4,light_eleven_three_m1_c0_u0_part3_row_5,light_eleven_three_m1_c0_u0_part3_row_6,light_eleven_three_m1_c0_u0_part3_row_7,light_eleven_three_m1_c0_u0_part3_row_8,light_eleven_three_m1_c0_u0_part3_row_9,light_eleven_three_m1_c0_u0_part3_row_10,light_eleven_three_m1_c0_u0_part3_row_11,light_eleven_three_m1_c0_u0_part3_row_12,light_eleven_three_m1_c0_u0_part3_row_13,light_eleven_three_m1_c0_u0_part3_row_14,light_eleven_three_m1_c0_u0_part3_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part3_checked
end Erdos151.Order67.RankTwelveSupport
