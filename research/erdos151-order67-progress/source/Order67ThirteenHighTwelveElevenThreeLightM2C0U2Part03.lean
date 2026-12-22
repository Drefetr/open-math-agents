import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part3 : List (Nat × Nat) := [
  (251965468708864, 4),
  (251965502263296, 4),
  (251965503311872, 4),
  (251965503344640, 55),
  (251965503345664, 54),
  (253029546856448, 4),
  (253063906594816, 4),
  (253064980336640, 4),
  (253065013891072, 4),
  (253065014939648, 920),
  (253065014972416, 903),
  (253065014973440, 886),
  (253098266333184, 4),
  (253099340075008, 4),
  (253099373629440, 4),
  (253099374678016, 4)]

private theorem light_eleven_three_m2_c0_u2_part3_row_0 : elevenReplayComputation 2 3 0 2 251965468708864 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_1 : elevenReplayComputation 2 3 0 2 251965502263296 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_2 : elevenReplayComputation 2 3 0 2 251965503311872 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_3 : elevenReplayComputation 2 3 0 2 251965503344640 55 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_4 : elevenReplayComputation 2 3 0 2 251965503345664 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_5 : elevenReplayComputation 2 3 0 2 253029546856448 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_6 : elevenReplayComputation 2 3 0 2 253063906594816 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_7 : elevenReplayComputation 2 3 0 2 253064980336640 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_8 : elevenReplayComputation 2 3 0 2 253065013891072 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_9 : elevenReplayComputation 2 3 0 2 253065014939648 920 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_10 : elevenReplayComputation 2 3 0 2 253065014972416 903 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_11 : elevenReplayComputation 2 3 0 2 253065014973440 886 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_12 : elevenReplayComputation 2 3 0 2 253098266333184 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_13 : elevenReplayComputation 2 3 0 2 253099340075008 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_14 : elevenReplayComputation 2 3 0 2 253099373629440 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part3_row_15 : elevenReplayComputation 2 3 0 2 253099374678016 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part3_checked : light_eleven_three_m2_c0_u2_part3.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part3,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part3_row_0,light_eleven_three_m2_c0_u2_part3_row_1,light_eleven_three_m2_c0_u2_part3_row_2,light_eleven_three_m2_c0_u2_part3_row_3,light_eleven_three_m2_c0_u2_part3_row_4,light_eleven_three_m2_c0_u2_part3_row_5,light_eleven_three_m2_c0_u2_part3_row_6,light_eleven_three_m2_c0_u2_part3_row_7,light_eleven_three_m2_c0_u2_part3_row_8,light_eleven_three_m2_c0_u2_part3_row_9,light_eleven_three_m2_c0_u2_part3_row_10,light_eleven_three_m2_c0_u2_part3_row_11,light_eleven_three_m2_c0_u2_part3_row_12,light_eleven_three_m2_c0_u2_part3_row_13,light_eleven_three_m2_c0_u2_part3_row_14,light_eleven_three_m2_c0_u2_part3_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part3_checked
end Erdos151.Order67.RankTwelveSupport
