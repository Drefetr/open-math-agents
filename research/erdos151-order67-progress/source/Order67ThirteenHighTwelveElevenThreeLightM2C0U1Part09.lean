import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part9 : List (Nat × Nat) := [
  (254235428198400, 2),
  (254235457423360, 2),
  (254235458471936, 2),
  (254235458504704, 2),
  (254235458505728, 2),
  (254235461617664, 2),
  (254235461650432, 2),
  (254235461651456, 2),
  (254235461748736, 2),
  (254235461749760, 2),
  (254235461752832, 2),
  (254235462666240, 2),
  (254235462699008, 2),
  (254235462700032, 2),
  (254235462797312, 2),
  (254235462798336, 2)]

private theorem light_eleven_three_m2_c0_u1_part9_row_0 : elevenReplayComputation 2 3 0 1 254235428198400 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_1 : elevenReplayComputation 2 3 0 1 254235457423360 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_2 : elevenReplayComputation 2 3 0 1 254235458471936 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_3 : elevenReplayComputation 2 3 0 1 254235458504704 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_4 : elevenReplayComputation 2 3 0 1 254235458505728 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_5 : elevenReplayComputation 2 3 0 1 254235461617664 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_6 : elevenReplayComputation 2 3 0 1 254235461650432 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_7 : elevenReplayComputation 2 3 0 1 254235461651456 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_8 : elevenReplayComputation 2 3 0 1 254235461748736 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_9 : elevenReplayComputation 2 3 0 1 254235461749760 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_10 : elevenReplayComputation 2 3 0 1 254235461752832 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_11 : elevenReplayComputation 2 3 0 1 254235462666240 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_12 : elevenReplayComputation 2 3 0 1 254235462699008 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_13 : elevenReplayComputation 2 3 0 1 254235462700032 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_14 : elevenReplayComputation 2 3 0 1 254235462797312 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part9_row_15 : elevenReplayComputation 2 3 0 1 254235462798336 2 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part9_checked : light_eleven_three_m2_c0_u1_part9.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part9,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part9_row_0,light_eleven_three_m2_c0_u1_part9_row_1,light_eleven_three_m2_c0_u1_part9_row_2,light_eleven_three_m2_c0_u1_part9_row_3,light_eleven_three_m2_c0_u1_part9_row_4,light_eleven_three_m2_c0_u1_part9_row_5,light_eleven_three_m2_c0_u1_part9_row_6,light_eleven_three_m2_c0_u1_part9_row_7,light_eleven_three_m2_c0_u1_part9_row_8,light_eleven_three_m2_c0_u1_part9_row_9,light_eleven_three_m2_c0_u1_part9_row_10,light_eleven_three_m2_c0_u1_part9_row_11,light_eleven_three_m2_c0_u1_part9_row_12,light_eleven_three_m2_c0_u1_part9_row_13,light_eleven_three_m2_c0_u1_part9_row_14,light_eleven_three_m2_c0_u1_part9_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part9_checked
end Erdos151.Order67.RankTwelveSupport
