import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u0_part6 : List (Nat × Nat) := [
  (254164457260032, 4),
  (254164457325568, 4),
  (254164457327616, 4),
  (254164522271744, 4),
  (254164524368896, 4),
  (254164524434432, 4),
  (254164524436480, 66),
  (254164526466048, 4),
  (254164526531584, 4),
  (254164526533632, 4),
  (254164526597120, 67),
  (254164526599168, 67),
  (254164526601216, 22),
  (254228812563456, 1),
  (254230960047104, 1),
  (254231027155968, 1)]

private theorem light_eleven_three_m2_c0_u0_part6_row_0 : elevenReplayComputation 2 3 0 0 254164457260032 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_1 : elevenReplayComputation 2 3 0 0 254164457325568 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_2 : elevenReplayComputation 2 3 0 0 254164457327616 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_3 : elevenReplayComputation 2 3 0 0 254164522271744 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_4 : elevenReplayComputation 2 3 0 0 254164524368896 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_5 : elevenReplayComputation 2 3 0 0 254164524434432 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_6 : elevenReplayComputation 2 3 0 0 254164524436480 66 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_7 : elevenReplayComputation 2 3 0 0 254164526466048 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_8 : elevenReplayComputation 2 3 0 0 254164526531584 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_9 : elevenReplayComputation 2 3 0 0 254164526533632 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_10 : elevenReplayComputation 2 3 0 0 254164526597120 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_11 : elevenReplayComputation 2 3 0 0 254164526599168 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_12 : elevenReplayComputation 2 3 0 0 254164526601216 22 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_13 : elevenReplayComputation 2 3 0 0 254228812563456 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_14 : elevenReplayComputation 2 3 0 0 254230960047104 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part6_row_15 : elevenReplayComputation 2 3 0 0 254231027155968 1 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u0_part6_checked : light_eleven_three_m2_c0_u0_part6.all (fun z => elevenReplayComputation 2 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u0_part6,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u0_part6_row_0,light_eleven_three_m2_c0_u0_part6_row_1,light_eleven_three_m2_c0_u0_part6_row_2,light_eleven_three_m2_c0_u0_part6_row_3,light_eleven_three_m2_c0_u0_part6_row_4,light_eleven_three_m2_c0_u0_part6_row_5,light_eleven_three_m2_c0_u0_part6_row_6,light_eleven_three_m2_c0_u0_part6_row_7,light_eleven_three_m2_c0_u0_part6_row_8,light_eleven_three_m2_c0_u0_part6_row_9,light_eleven_three_m2_c0_u0_part6_row_10,light_eleven_three_m2_c0_u0_part6_row_11,light_eleven_three_m2_c0_u0_part6_row_12,light_eleven_three_m2_c0_u0_part6_row_13,light_eleven_three_m2_c0_u0_part6_row_14,light_eleven_three_m2_c0_u0_part6_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u0_part6_checked
end Erdos151.Order67.RankTwelveSupport
