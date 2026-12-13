import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u0_part8 : List (Nat × Nat) := [
  (254233246075904, 1),
  (254233246077952, 1),
  (254235255014400, 1),
  (254235322123264, 1),
  (254235324220416, 1),
  (254235324285952, 1),
  (254235324288000, 1),
  (254235389232128, 1),
  (254235391329280, 1),
  (254235391394816, 1),
  (254235391396864, 1),
  (254235393426432, 1),
  (254235393491968, 1),
  (254235393494016, 1),
  (254235393557504, 1),
  (254235393559552, 1)]

private theorem light_eleven_three_m2_c0_u0_part8_row_0 : elevenReplayComputation 2 3 0 0 254233246075904 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_1 : elevenReplayComputation 2 3 0 0 254233246077952 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_2 : elevenReplayComputation 2 3 0 0 254235255014400 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_3 : elevenReplayComputation 2 3 0 0 254235322123264 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_4 : elevenReplayComputation 2 3 0 0 254235324220416 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_5 : elevenReplayComputation 2 3 0 0 254235324285952 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_6 : elevenReplayComputation 2 3 0 0 254235324288000 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_7 : elevenReplayComputation 2 3 0 0 254235389232128 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_8 : elevenReplayComputation 2 3 0 0 254235391329280 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_9 : elevenReplayComputation 2 3 0 0 254235391394816 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_10 : elevenReplayComputation 2 3 0 0 254235391396864 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_11 : elevenReplayComputation 2 3 0 0 254235393426432 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_12 : elevenReplayComputation 2 3 0 0 254235393491968 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_13 : elevenReplayComputation 2 3 0 0 254235393494016 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_14 : elevenReplayComputation 2 3 0 0 254235393557504 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part8_row_15 : elevenReplayComputation 2 3 0 0 254235393559552 1 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u0_part8_checked : light_eleven_three_m2_c0_u0_part8.all (fun z => elevenReplayComputation 2 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u0_part8,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u0_part8_row_0,light_eleven_three_m2_c0_u0_part8_row_1,light_eleven_three_m2_c0_u0_part8_row_2,light_eleven_three_m2_c0_u0_part8_row_3,light_eleven_three_m2_c0_u0_part8_row_4,light_eleven_three_m2_c0_u0_part8_row_5,light_eleven_three_m2_c0_u0_part8_row_6,light_eleven_three_m2_c0_u0_part8_row_7,light_eleven_three_m2_c0_u0_part8_row_8,light_eleven_three_m2_c0_u0_part8_row_9,light_eleven_three_m2_c0_u0_part8_row_10,light_eleven_three_m2_c0_u0_part8_row_11,light_eleven_three_m2_c0_u0_part8_row_12,light_eleven_three_m2_c0_u0_part8_row_13,light_eleven_three_m2_c0_u0_part8_row_14,light_eleven_three_m2_c0_u0_part8_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u0_part8_checked
end Erdos151.Order67.RankTwelveSupport
