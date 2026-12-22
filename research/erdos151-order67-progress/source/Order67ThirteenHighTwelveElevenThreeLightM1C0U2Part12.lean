import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part12 : List (Nat × Nat) := [
  (254235461719168, 3),
  (254235461719200, 3),
  (254235461750912, 3),
  (254235461751936, 3),
  (254235461751968, 3),
  (254235461752960, 3),
  (254235461752992, 3),
  (254235461753024, 3),
  (254235462733952, 3),
  (254235462766720, 3),
  (254235462767744, 3),
  (254235462767776, 3),
  (254235462799488, 3),
  (254235462800512, 3),
  (254235462800544, 3),
  (254235462801536, 3)]

private theorem light_eleven_three_m1_c0_u2_part12_row_0 : elevenReplayComputation 1 3 0 2 254235461719168 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_1 : elevenReplayComputation 1 3 0 2 254235461719200 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_2 : elevenReplayComputation 1 3 0 2 254235461750912 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_3 : elevenReplayComputation 1 3 0 2 254235461751936 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_4 : elevenReplayComputation 1 3 0 2 254235461751968 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_5 : elevenReplayComputation 1 3 0 2 254235461752960 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_6 : elevenReplayComputation 1 3 0 2 254235461752992 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_7 : elevenReplayComputation 1 3 0 2 254235461753024 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_8 : elevenReplayComputation 1 3 0 2 254235462733952 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_9 : elevenReplayComputation 1 3 0 2 254235462766720 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_10 : elevenReplayComputation 1 3 0 2 254235462767744 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_11 : elevenReplayComputation 1 3 0 2 254235462767776 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_12 : elevenReplayComputation 1 3 0 2 254235462799488 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_13 : elevenReplayComputation 1 3 0 2 254235462800512 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_14 : elevenReplayComputation 1 3 0 2 254235462800544 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part12_row_15 : elevenReplayComputation 1 3 0 2 254235462801536 3 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part12_checked : light_eleven_three_m1_c0_u2_part12.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part12,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part12_row_0,light_eleven_three_m1_c0_u2_part12_row_1,light_eleven_three_m1_c0_u2_part12_row_2,light_eleven_three_m1_c0_u2_part12_row_3,light_eleven_three_m1_c0_u2_part12_row_4,light_eleven_three_m1_c0_u2_part12_row_5,light_eleven_three_m1_c0_u2_part12_row_6,light_eleven_three_m1_c0_u2_part12_row_7,light_eleven_three_m1_c0_u2_part12_row_8,light_eleven_three_m1_c0_u2_part12_row_9,light_eleven_three_m1_c0_u2_part12_row_10,light_eleven_three_m1_c0_u2_part12_row_11,light_eleven_three_m1_c0_u2_part12_row_12,light_eleven_three_m1_c0_u2_part12_row_13,light_eleven_three_m1_c0_u2_part12_row_14,light_eleven_three_m1_c0_u2_part12_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part12_checked
end Erdos151.Order67.RankTwelveSupport
