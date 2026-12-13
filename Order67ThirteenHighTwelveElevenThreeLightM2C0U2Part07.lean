import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part7 : List (Nat × Nat) := [
  (254233246044160, 3),
  (254233246076928, 3),
  (254233246077952, 3),
  (254234285182976, 3),
  (254234318737408, 3),
  (254234319785984, 3),
  (254234319818752, 3),
  (254234319819776, 3),
  (254234352291840, 3),
  (254234353340416, 3),
  (254234353373184, 3),
  (254234353374208, 3),
  (254234354388992, 3),
  (254234354421760, 3),
  (254234354422784, 3),
  (254234354454528, 3)]

private theorem light_eleven_three_m2_c0_u2_part7_row_0 : elevenReplayComputation 2 3 0 2 254233246044160 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_1 : elevenReplayComputation 2 3 0 2 254233246076928 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_2 : elevenReplayComputation 2 3 0 2 254233246077952 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_3 : elevenReplayComputation 2 3 0 2 254234285182976 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_4 : elevenReplayComputation 2 3 0 2 254234318737408 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_5 : elevenReplayComputation 2 3 0 2 254234319785984 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_6 : elevenReplayComputation 2 3 0 2 254234319818752 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_7 : elevenReplayComputation 2 3 0 2 254234319819776 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_8 : elevenReplayComputation 2 3 0 2 254234352291840 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_9 : elevenReplayComputation 2 3 0 2 254234353340416 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_10 : elevenReplayComputation 2 3 0 2 254234353373184 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_11 : elevenReplayComputation 2 3 0 2 254234353374208 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_12 : elevenReplayComputation 2 3 0 2 254234354388992 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_13 : elevenReplayComputation 2 3 0 2 254234354421760 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_14 : elevenReplayComputation 2 3 0 2 254234354422784 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part7_row_15 : elevenReplayComputation 2 3 0 2 254234354454528 3 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part7_checked : light_eleven_three_m2_c0_u2_part7.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part7,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part7_row_0,light_eleven_three_m2_c0_u2_part7_row_1,light_eleven_three_m2_c0_u2_part7_row_2,light_eleven_three_m2_c0_u2_part7_row_3,light_eleven_three_m2_c0_u2_part7_row_4,light_eleven_three_m2_c0_u2_part7_row_5,light_eleven_three_m2_c0_u2_part7_row_6,light_eleven_three_m2_c0_u2_part7_row_7,light_eleven_three_m2_c0_u2_part7_row_8,light_eleven_three_m2_c0_u2_part7_row_9,light_eleven_three_m2_c0_u2_part7_row_10,light_eleven_three_m2_c0_u2_part7_row_11,light_eleven_three_m2_c0_u2_part7_row_12,light_eleven_three_m2_c0_u2_part7_row_13,light_eleven_three_m2_c0_u2_part7_row_14,light_eleven_three_m2_c0_u2_part7_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part7_checked
end Erdos151.Order67.RankTwelveSupport
