import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part3 : List (Nat × Nat) := [
  (217916110967968, 4),
  (217916110999680, 14727),
  (217916111000704, 14454),
  (217916111000736, 66),
  (217916111001728, 14454),
  (217916111001760, 14181),
  (217916111001792, 14181),
  (250830523601024, 4),
  (251930035228800, 4),
  (251964394967168, 4),
  (251965468708992, 4),
  (251965502263424, 4),
  (251965503312000, 4),
  (251965503344768, 903),
  (251965503345792, 886),
  (251965503345824, 869)]

private theorem light_eleven_three_m1_c0_u2_part3_row_0 : elevenReplayComputation 1 3 0 2 217916110967968 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_1 : elevenReplayComputation 1 3 0 2 217916110999680 14727 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_2 : elevenReplayComputation 1 3 0 2 217916111000704 14454 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_3 : elevenReplayComputation 1 3 0 2 217916111000736 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_4 : elevenReplayComputation 1 3 0 2 217916111001728 14454 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_5 : elevenReplayComputation 1 3 0 2 217916111001760 14181 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_6 : elevenReplayComputation 1 3 0 2 217916111001792 14181 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_7 : elevenReplayComputation 1 3 0 2 250830523601024 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_8 : elevenReplayComputation 1 3 0 2 251930035228800 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_9 : elevenReplayComputation 1 3 0 2 251964394967168 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_10 : elevenReplayComputation 1 3 0 2 251965468708992 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_11 : elevenReplayComputation 1 3 0 2 251965502263424 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_12 : elevenReplayComputation 1 3 0 2 251965503312000 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_13 : elevenReplayComputation 1 3 0 2 251965503344768 903 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_14 : elevenReplayComputation 1 3 0 2 251965503345792 886 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part3_row_15 : elevenReplayComputation 1 3 0 2 251965503345824 869 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part3_checked : light_eleven_three_m1_c0_u2_part3.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part3,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part3_row_0,light_eleven_three_m1_c0_u2_part3_row_1,light_eleven_three_m1_c0_u2_part3_row_2,light_eleven_three_m1_c0_u2_part3_row_3,light_eleven_three_m1_c0_u2_part3_row_4,light_eleven_three_m1_c0_u2_part3_row_5,light_eleven_three_m1_c0_u2_part3_row_6,light_eleven_three_m1_c0_u2_part3_row_7,light_eleven_three_m1_c0_u2_part3_row_8,light_eleven_three_m1_c0_u2_part3_row_9,light_eleven_three_m1_c0_u2_part3_row_10,light_eleven_three_m1_c0_u2_part3_row_11,light_eleven_three_m1_c0_u2_part3_row_12,light_eleven_three_m1_c0_u2_part3_row_13,light_eleven_three_m1_c0_u2_part3_row_14,light_eleven_three_m1_c0_u2_part3_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part3_checked
end Erdos151.Order67.RankTwelveSupport
