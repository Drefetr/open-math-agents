import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part12 : List (Nat × Nat) := [
  (254235461651520, 2),
  (254235461651552, 2),
  (254235461748800, 2),
  (254235461749824, 2),
  (254235461749856, 2),
  (254235461752896, 2),
  (254235461752928, 2),
  (254235461753024, 2),
  (254235462666304, 2),
  (254235462699072, 2),
  (254235462700096, 2),
  (254235462700128, 2),
  (254235462797376, 2),
  (254235462798400, 2),
  (254235462798432, 2),
  (254235462801472, 2)]

private theorem light_eleven_three_m1_c0_u1_part12_row_0 : elevenReplayComputation 1 3 0 1 254235461651520 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_1 : elevenReplayComputation 1 3 0 1 254235461651552 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_2 : elevenReplayComputation 1 3 0 1 254235461748800 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_3 : elevenReplayComputation 1 3 0 1 254235461749824 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_4 : elevenReplayComputation 1 3 0 1 254235461749856 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_5 : elevenReplayComputation 1 3 0 1 254235461752896 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_6 : elevenReplayComputation 1 3 0 1 254235461752928 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_7 : elevenReplayComputation 1 3 0 1 254235461753024 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_8 : elevenReplayComputation 1 3 0 1 254235462666304 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_9 : elevenReplayComputation 1 3 0 1 254235462699072 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_10 : elevenReplayComputation 1 3 0 1 254235462700096 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_11 : elevenReplayComputation 1 3 0 1 254235462700128 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_12 : elevenReplayComputation 1 3 0 1 254235462797376 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_13 : elevenReplayComputation 1 3 0 1 254235462798400 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_14 : elevenReplayComputation 1 3 0 1 254235462798432 2 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part12_row_15 : elevenReplayComputation 1 3 0 1 254235462801472 2 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part12_checked : light_eleven_three_m1_c0_u1_part12.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part12,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part12_row_0,light_eleven_three_m1_c0_u1_part12_row_1,light_eleven_three_m1_c0_u1_part12_row_2,light_eleven_three_m1_c0_u1_part12_row_3,light_eleven_three_m1_c0_u1_part12_row_4,light_eleven_three_m1_c0_u1_part12_row_5,light_eleven_three_m1_c0_u1_part12_row_6,light_eleven_three_m1_c0_u1_part12_row_7,light_eleven_three_m1_c0_u1_part12_row_8,light_eleven_three_m1_c0_u1_part12_row_9,light_eleven_three_m1_c0_u1_part12_row_10,light_eleven_three_m1_c0_u1_part12_row_11,light_eleven_three_m1_c0_u1_part12_row_12,light_eleven_three_m1_c0_u1_part12_row_13,light_eleven_three_m1_c0_u1_part12_row_14,light_eleven_three_m1_c0_u1_part12_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part12_checked
end Erdos151.Order67.RankTwelveSupport
