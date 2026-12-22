import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part10 : List (Nat × Nat) := [
  (254234354455712, 53),
  (254234354456704, 54),
  (254234354456736, 53),
  (254234354456768, 53),
  (254235358924928, 3),
  (254235392479360, 3),
  (254235393527936, 3),
  (254235393560704, 3),
  (254235393561728, 3),
  (254235393561760, 3),
  (254235426033792, 3),
  (254235427082368, 3),
  (254235427115136, 3),
  (254235427116160, 3),
  (254235427116192, 3),
  (254235428130944, 3)]

private theorem light_eleven_three_m1_c0_u2_part10_row_0 : elevenReplayComputation 1 3 0 2 254234354455712 53 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_1 : elevenReplayComputation 1 3 0 2 254234354456704 54 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_2 : elevenReplayComputation 1 3 0 2 254234354456736 53 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_3 : elevenReplayComputation 1 3 0 2 254234354456768 53 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_4 : elevenReplayComputation 1 3 0 2 254235358924928 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_5 : elevenReplayComputation 1 3 0 2 254235392479360 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_6 : elevenReplayComputation 1 3 0 2 254235393527936 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_7 : elevenReplayComputation 1 3 0 2 254235393560704 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_8 : elevenReplayComputation 1 3 0 2 254235393561728 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_9 : elevenReplayComputation 1 3 0 2 254235393561760 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_10 : elevenReplayComputation 1 3 0 2 254235426033792 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_11 : elevenReplayComputation 1 3 0 2 254235427082368 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_12 : elevenReplayComputation 1 3 0 2 254235427115136 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_13 : elevenReplayComputation 1 3 0 2 254235427116160 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_14 : elevenReplayComputation 1 3 0 2 254235427116192 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part10_row_15 : elevenReplayComputation 1 3 0 2 254235428130944 3 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part10_checked : light_eleven_three_m1_c0_u2_part10.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part10,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part10_row_0,light_eleven_three_m1_c0_u2_part10_row_1,light_eleven_three_m1_c0_u2_part10_row_2,light_eleven_three_m1_c0_u2_part10_row_3,light_eleven_three_m1_c0_u2_part10_row_4,light_eleven_three_m1_c0_u2_part10_row_5,light_eleven_three_m1_c0_u2_part10_row_6,light_eleven_three_m1_c0_u2_part10_row_7,light_eleven_three_m1_c0_u2_part10_row_8,light_eleven_three_m1_c0_u2_part10_row_9,light_eleven_three_m1_c0_u2_part10_row_10,light_eleven_three_m1_c0_u2_part10_row_11,light_eleven_three_m1_c0_u2_part10_row_12,light_eleven_three_m1_c0_u2_part10_row_13,light_eleven_three_m1_c0_u2_part10_row_14,light_eleven_three_m1_c0_u2_part10_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part10_checked
end Erdos151.Order67.RankTwelveSupport
