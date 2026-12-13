import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part0 : List (Nat × Nat) := [
  (72638703667264, 4),
  (107823075756096, 4),
  (108922587383872, 4),
  (108956947122240, 4),
  (108958020864064, 4),
  (108958054418496, 4),
  (108958055467072, 4),
  (108958055499840, 10631),
  (108958055500864, 10358),
  (108958055500896, 10085),
  (213376192022592, 4),
  (214475703650368, 4),
  (214510063388736, 4),
  (214511137130560, 4),
  (214511170684992, 4),
  (214511171733568, 4)]

private theorem light_eleven_three_m1_c0_u1_part0_row_0 : elevenReplayComputation 1 3 0 1 72638703667264 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_1 : elevenReplayComputation 1 3 0 1 107823075756096 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_2 : elevenReplayComputation 1 3 0 1 108922587383872 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_3 : elevenReplayComputation 1 3 0 1 108956947122240 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_4 : elevenReplayComputation 1 3 0 1 108958020864064 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_5 : elevenReplayComputation 1 3 0 1 108958054418496 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_6 : elevenReplayComputation 1 3 0 1 108958055467072 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_7 : elevenReplayComputation 1 3 0 1 108958055499840 10631 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_8 : elevenReplayComputation 1 3 0 1 108958055500864 10358 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_9 : elevenReplayComputation 1 3 0 1 108958055500896 10085 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_10 : elevenReplayComputation 1 3 0 1 213376192022592 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_11 : elevenReplayComputation 1 3 0 1 214475703650368 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_12 : elevenReplayComputation 1 3 0 1 214510063388736 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_13 : elevenReplayComputation 1 3 0 1 214511137130560 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_14 : elevenReplayComputation 1 3 0 1 214511170684992 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part0_row_15 : elevenReplayComputation 1 3 0 1 214511171733568 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part0_checked : light_eleven_three_m1_c0_u1_part0.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part0,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part0_row_0,light_eleven_three_m1_c0_u1_part0_row_1,light_eleven_three_m1_c0_u1_part0_row_2,light_eleven_three_m1_c0_u1_part0_row_3,light_eleven_three_m1_c0_u1_part0_row_4,light_eleven_three_m1_c0_u1_part0_row_5,light_eleven_three_m1_c0_u1_part0_row_6,light_eleven_three_m1_c0_u1_part0_row_7,light_eleven_three_m1_c0_u1_part0_row_8,light_eleven_three_m1_c0_u1_part0_row_9,light_eleven_three_m1_c0_u1_part0_row_10,light_eleven_three_m1_c0_u1_part0_row_11,light_eleven_three_m1_c0_u1_part0_row_12,light_eleven_three_m1_c0_u1_part0_row_13,light_eleven_three_m1_c0_u1_part0_row_14,light_eleven_three_m1_c0_u1_part0_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part0_checked
end Erdos151.Order67.RankTwelveSupport
