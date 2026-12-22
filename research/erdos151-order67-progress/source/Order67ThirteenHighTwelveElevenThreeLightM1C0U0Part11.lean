import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part11 : List (Nat × Nat) := [
  (254235393492000, 1),
  (254235393494048, 1),
  (254235393494112, 1),
  (254235393557536, 1),
  (254235393559584, 1),
  (254235393559648, 1),
  (254235393561632, 1),
  (254235393561696, 1),
  (254235393561760, 1),
  (254235456341024, 1),
  (254235458438176, 1),
  (254235458503712, 1),
  (254235458505760, 1),
  (254235458505824, 1),
  (254235460535328, 1),
  (254235460600864, 1)]

private theorem light_eleven_three_m1_c0_u0_part11_row_0 : elevenReplayComputation 1 3 0 0 254235393492000 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_1 : elevenReplayComputation 1 3 0 0 254235393494048 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_2 : elevenReplayComputation 1 3 0 0 254235393494112 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_3 : elevenReplayComputation 1 3 0 0 254235393557536 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_4 : elevenReplayComputation 1 3 0 0 254235393559584 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_5 : elevenReplayComputation 1 3 0 0 254235393559648 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_6 : elevenReplayComputation 1 3 0 0 254235393561632 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_7 : elevenReplayComputation 1 3 0 0 254235393561696 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_8 : elevenReplayComputation 1 3 0 0 254235393561760 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_9 : elevenReplayComputation 1 3 0 0 254235456341024 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_10 : elevenReplayComputation 1 3 0 0 254235458438176 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_11 : elevenReplayComputation 1 3 0 0 254235458503712 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_12 : elevenReplayComputation 1 3 0 0 254235458505760 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_13 : elevenReplayComputation 1 3 0 0 254235458505824 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_14 : elevenReplayComputation 1 3 0 0 254235460535328 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part11_row_15 : elevenReplayComputation 1 3 0 0 254235460600864 1 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part11_checked : light_eleven_three_m1_c0_u0_part11.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part11,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part11_row_0,light_eleven_three_m1_c0_u0_part11_row_1,light_eleven_three_m1_c0_u0_part11_row_2,light_eleven_three_m1_c0_u0_part11_row_3,light_eleven_three_m1_c0_u0_part11_row_4,light_eleven_three_m1_c0_u0_part11_row_5,light_eleven_three_m1_c0_u0_part11_row_6,light_eleven_three_m1_c0_u0_part11_row_7,light_eleven_three_m1_c0_u0_part11_row_8,light_eleven_three_m1_c0_u0_part11_row_9,light_eleven_three_m1_c0_u0_part11_row_10,light_eleven_three_m1_c0_u0_part11_row_11,light_eleven_three_m1_c0_u0_part11_row_12,light_eleven_three_m1_c0_u0_part11_row_13,light_eleven_three_m1_c0_u0_part11_row_14,light_eleven_three_m1_c0_u0_part11_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part11_checked
end Erdos151.Order67.RankTwelveSupport
