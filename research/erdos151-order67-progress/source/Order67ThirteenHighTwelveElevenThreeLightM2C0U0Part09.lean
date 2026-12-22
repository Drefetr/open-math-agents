import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u0_part9 : List (Nat × Nat) := [
  (254235393561600, 1),
  (254235456340992, 1),
  (254235458438144, 1),
  (254235458503680, 1),
  (254235458505728, 1),
  (254235460535296, 1),
  (254235460600832, 1),
  (254235460602880, 1),
  (254235460666368, 1),
  (254235460668416, 1),
  (254235460670464, 1),
  (254235462632448, 1),
  (254235462697984, 1),
  (254235462700032, 1),
  (254235462763520, 1),
  (254235462765568, 1)]

private theorem light_eleven_three_m2_c0_u0_part9_row_0 : elevenReplayComputation 2 3 0 0 254235393561600 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_1 : elevenReplayComputation 2 3 0 0 254235456340992 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_2 : elevenReplayComputation 2 3 0 0 254235458438144 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_3 : elevenReplayComputation 2 3 0 0 254235458503680 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_4 : elevenReplayComputation 2 3 0 0 254235458505728 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_5 : elevenReplayComputation 2 3 0 0 254235460535296 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_6 : elevenReplayComputation 2 3 0 0 254235460600832 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_7 : elevenReplayComputation 2 3 0 0 254235460602880 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_8 : elevenReplayComputation 2 3 0 0 254235460666368 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_9 : elevenReplayComputation 2 3 0 0 254235460668416 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_10 : elevenReplayComputation 2 3 0 0 254235460670464 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_11 : elevenReplayComputation 2 3 0 0 254235462632448 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_12 : elevenReplayComputation 2 3 0 0 254235462697984 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_13 : elevenReplayComputation 2 3 0 0 254235462700032 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_14 : elevenReplayComputation 2 3 0 0 254235462763520 1 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u0_part9_row_15 : elevenReplayComputation 2 3 0 0 254235462765568 1 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u0_part9_checked : light_eleven_three_m2_c0_u0_part9.all (fun z => elevenReplayComputation 2 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u0_part9,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u0_part9_row_0,light_eleven_three_m2_c0_u0_part9_row_1,light_eleven_three_m2_c0_u0_part9_row_2,light_eleven_three_m2_c0_u0_part9_row_3,light_eleven_three_m2_c0_u0_part9_row_4,light_eleven_three_m2_c0_u0_part9_row_5,light_eleven_three_m2_c0_u0_part9_row_6,light_eleven_three_m2_c0_u0_part9_row_7,light_eleven_three_m2_c0_u0_part9_row_8,light_eleven_three_m2_c0_u0_part9_row_9,light_eleven_three_m2_c0_u0_part9_row_10,light_eleven_three_m2_c0_u0_part9_row_11,light_eleven_three_m2_c0_u0_part9_row_12,light_eleven_three_m2_c0_u0_part9_row_13,light_eleven_three_m2_c0_u0_part9_row_14,light_eleven_three_m2_c0_u0_part9_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u0_part9_checked
end Erdos151.Order67.RankTwelveSupport
