import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part9 : List (Nat × Nat) := [
  (254235428198400, 3),
  (254235459588096, 3),
  (254235460636672, 3),
  (254235460669440, 3),
  (254235460670464, 3),
  (254235461685248, 3),
  (254235461718016, 3),
  (254235461719040, 3),
  (254235461750784, 3),
  (254235461751808, 3),
  (254235461752832, 3),
  (254235462733824, 3),
  (254235462766592, 3),
  (254235462767616, 3),
  (254235462799360, 3),
  (254235462800384, 3)]

private theorem light_eleven_three_m2_c0_u2_part9_row_0 : elevenReplayComputation 2 3 0 2 254235428198400 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_1 : elevenReplayComputation 2 3 0 2 254235459588096 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_2 : elevenReplayComputation 2 3 0 2 254235460636672 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_3 : elevenReplayComputation 2 3 0 2 254235460669440 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_4 : elevenReplayComputation 2 3 0 2 254235460670464 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_5 : elevenReplayComputation 2 3 0 2 254235461685248 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_6 : elevenReplayComputation 2 3 0 2 254235461718016 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_7 : elevenReplayComputation 2 3 0 2 254235461719040 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_8 : elevenReplayComputation 2 3 0 2 254235461750784 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_9 : elevenReplayComputation 2 3 0 2 254235461751808 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_10 : elevenReplayComputation 2 3 0 2 254235461752832 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_11 : elevenReplayComputation 2 3 0 2 254235462733824 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_12 : elevenReplayComputation 2 3 0 2 254235462766592 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_13 : elevenReplayComputation 2 3 0 2 254235462767616 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_14 : elevenReplayComputation 2 3 0 2 254235462799360 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part9_row_15 : elevenReplayComputation 2 3 0 2 254235462800384 3 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part9_checked : light_eleven_three_m2_c0_u2_part9.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part9,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part9_row_0,light_eleven_three_m2_c0_u2_part9_row_1,light_eleven_three_m2_c0_u2_part9_row_2,light_eleven_three_m2_c0_u2_part9_row_3,light_eleven_three_m2_c0_u2_part9_row_4,light_eleven_three_m2_c0_u2_part9_row_5,light_eleven_three_m2_c0_u2_part9_row_6,light_eleven_three_m2_c0_u2_part9_row_7,light_eleven_three_m2_c0_u2_part9_row_8,light_eleven_three_m2_c0_u2_part9_row_9,light_eleven_three_m2_c0_u2_part9_row_10,light_eleven_three_m2_c0_u2_part9_row_11,light_eleven_three_m2_c0_u2_part9_row_12,light_eleven_three_m2_c0_u2_part9_row_13,light_eleven_three_m2_c0_u2_part9_row_14,light_eleven_three_m2_c0_u2_part9_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part9_checked
end Erdos151.Order67.RankTwelveSupport
