import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part11 : List (Nat × Nat) := [
  (254235428096064, 2),
  (254235428097088, 2),
  (254235428097120, 2),
  (254235428194368, 2),
  (254235428195392, 2),
  (254235428195424, 2),
  (254235428198464, 2),
  (254235428198496, 2),
  (254235428198592, 2),
  (254235457423424, 2),
  (254235458472000, 2),
  (254235458504768, 2),
  (254235458505792, 2),
  (254235458505824, 2),
  (254235461617728, 2),
  (254235461650496, 2)]

private theorem light_eleven_three_m1_c0_u1_part11_row_0 : elevenReplayComputation 1 3 0 1 254235428096064 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_1 : elevenReplayComputation 1 3 0 1 254235428097088 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_2 : elevenReplayComputation 1 3 0 1 254235428097120 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_3 : elevenReplayComputation 1 3 0 1 254235428194368 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_4 : elevenReplayComputation 1 3 0 1 254235428195392 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_5 : elevenReplayComputation 1 3 0 1 254235428195424 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_6 : elevenReplayComputation 1 3 0 1 254235428198464 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_7 : elevenReplayComputation 1 3 0 1 254235428198496 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_8 : elevenReplayComputation 1 3 0 1 254235428198592 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_9 : elevenReplayComputation 1 3 0 1 254235457423424 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_10 : elevenReplayComputation 1 3 0 1 254235458472000 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_11 : elevenReplayComputation 1 3 0 1 254235458504768 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_12 : elevenReplayComputation 1 3 0 1 254235458505792 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_13 : elevenReplayComputation 1 3 0 1 254235458505824 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_14 : elevenReplayComputation 1 3 0 1 254235461617728 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part11_row_15 : elevenReplayComputation 1 3 0 1 254235461650496 2 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part11_checked : light_eleven_three_m1_c0_u1_part11.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part11,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part11_row_0,light_eleven_three_m1_c0_u1_part11_row_1,light_eleven_three_m1_c0_u1_part11_row_2,light_eleven_three_m1_c0_u1_part11_row_3,light_eleven_three_m1_c0_u1_part11_row_4,light_eleven_three_m1_c0_u1_part11_row_5,light_eleven_three_m1_c0_u1_part11_row_6,light_eleven_three_m1_c0_u1_part11_row_7,light_eleven_three_m1_c0_u1_part11_row_8,light_eleven_three_m1_c0_u1_part11_row_9,light_eleven_three_m1_c0_u1_part11_row_10,light_eleven_three_m1_c0_u1_part11_row_11,light_eleven_three_m1_c0_u1_part11_row_12,light_eleven_three_m1_c0_u1_part11_row_13,light_eleven_three_m1_c0_u1_part11_row_14,light_eleven_three_m1_c0_u1_part11_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part11_checked
end Erdos151.Order67.RankTwelveSupport
