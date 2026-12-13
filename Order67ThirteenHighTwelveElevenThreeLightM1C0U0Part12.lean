import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part12 : List (Nat × Nat) := [
  (254235460602912, 1),
  (254235460602976, 1),
  (254235460666400, 1),
  (254235460668448, 1),
  (254235460668512, 1),
  (254235460670496, 1),
  (254235460670560, 1),
  (254235460670624, 1),
  (254235462632480, 1),
  (254235462698016, 1),
  (254235462700064, 1),
  (254235462700128, 1),
  (254235462763552, 1),
  (254235462765600, 1),
  (254235462765664, 1),
  (254235462767648, 1)]

private theorem light_eleven_three_m1_c0_u0_part12_row_0 : elevenReplayComputation 1 3 0 0 254235460602912 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_1 : elevenReplayComputation 1 3 0 0 254235460602976 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_2 : elevenReplayComputation 1 3 0 0 254235460666400 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_3 : elevenReplayComputation 1 3 0 0 254235460668448 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_4 : elevenReplayComputation 1 3 0 0 254235460668512 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_5 : elevenReplayComputation 1 3 0 0 254235460670496 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_6 : elevenReplayComputation 1 3 0 0 254235460670560 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_7 : elevenReplayComputation 1 3 0 0 254235460670624 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_8 : elevenReplayComputation 1 3 0 0 254235462632480 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_9 : elevenReplayComputation 1 3 0 0 254235462698016 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_10 : elevenReplayComputation 1 3 0 0 254235462700064 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_11 : elevenReplayComputation 1 3 0 0 254235462700128 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_12 : elevenReplayComputation 1 3 0 0 254235462763552 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_13 : elevenReplayComputation 1 3 0 0 254235462765600 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_14 : elevenReplayComputation 1 3 0 0 254235462765664 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part12_row_15 : elevenReplayComputation 1 3 0 0 254235462767648 1 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part12_checked : light_eleven_three_m1_c0_u0_part12.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part12,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part12_row_0,light_eleven_three_m1_c0_u0_part12_row_1,light_eleven_three_m1_c0_u0_part12_row_2,light_eleven_three_m1_c0_u0_part12_row_3,light_eleven_three_m1_c0_u0_part12_row_4,light_eleven_three_m1_c0_u0_part12_row_5,light_eleven_three_m1_c0_u0_part12_row_6,light_eleven_three_m1_c0_u0_part12_row_7,light_eleven_three_m1_c0_u0_part12_row_8,light_eleven_three_m1_c0_u0_part12_row_9,light_eleven_three_m1_c0_u0_part12_row_10,light_eleven_three_m1_c0_u0_part12_row_11,light_eleven_three_m1_c0_u0_part12_row_12,light_eleven_three_m1_c0_u0_part12_row_13,light_eleven_three_m1_c0_u0_part12_row_14,light_eleven_three_m1_c0_u0_part12_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part12_checked
end Erdos151.Order67.RankTwelveSupport
