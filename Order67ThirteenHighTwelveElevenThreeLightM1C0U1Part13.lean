import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part13 : List (Nat × Nat) := [
  (254235462801504, 2),
  (254235462801600, 2),
  (254235462830144, 2),
  (254235462831168, 2),
  (254235462831200, 2),
  (254235462834240, 2),
  (254235462834272, 2),
  (254235462834368, 2),
  (254235462835264, 2),
  (254235462835296, 2),
  (254235462835392, 2),
  (254235462835424, 2)]

private theorem light_eleven_three_m1_c0_u1_part13_row_0 : elevenReplayComputation 1 3 0 1 254235462801504 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_1 : elevenReplayComputation 1 3 0 1 254235462801600 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_2 : elevenReplayComputation 1 3 0 1 254235462830144 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_3 : elevenReplayComputation 1 3 0 1 254235462831168 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_4 : elevenReplayComputation 1 3 0 1 254235462831200 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_5 : elevenReplayComputation 1 3 0 1 254235462834240 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_6 : elevenReplayComputation 1 3 0 1 254235462834272 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_7 : elevenReplayComputation 1 3 0 1 254235462834368 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_8 : elevenReplayComputation 1 3 0 1 254235462835264 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_9 : elevenReplayComputation 1 3 0 1 254235462835296 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_10 : elevenReplayComputation 1 3 0 1 254235462835392 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part13_row_11 : elevenReplayComputation 1 3 0 1 254235462835424 2 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part13_checked : light_eleven_three_m1_c0_u1_part13.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part13,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part13_row_0,light_eleven_three_m1_c0_u1_part13_row_1,light_eleven_three_m1_c0_u1_part13_row_2,light_eleven_three_m1_c0_u1_part13_row_3,light_eleven_three_m1_c0_u1_part13_row_4,light_eleven_three_m1_c0_u1_part13_row_5,light_eleven_three_m1_c0_u1_part13_row_6,light_eleven_three_m1_c0_u1_part13_row_7,light_eleven_three_m1_c0_u1_part13_row_8,light_eleven_three_m1_c0_u1_part13_row_9,light_eleven_three_m1_c0_u1_part13_row_10,light_eleven_three_m1_c0_u1_part13_row_11,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part13_checked
end Erdos151.Order67.RankTwelveSupport
