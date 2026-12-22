import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part10 : List (Nat × Nat) := [
  (254233246076000, 67),
  (254233246077984, 67),
  (254233246078048, 67),
  (254233246078112, 21),
  (254235255014432, 1),
  (254235322123296, 1),
  (254235324220448, 1),
  (254235324285984, 1),
  (254235324288032, 1),
  (254235324288096, 1),
  (254235389232160, 1),
  (254235391329312, 1),
  (254235391394848, 1),
  (254235391396896, 1),
  (254235391396960, 1),
  (254235393426464, 1)]

private theorem light_eleven_three_m1_c0_u0_part10_row_0 : elevenReplayComputation 1 3 0 0 254233246076000 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_1 : elevenReplayComputation 1 3 0 0 254233246077984 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_2 : elevenReplayComputation 1 3 0 0 254233246078048 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_3 : elevenReplayComputation 1 3 0 0 254233246078112 21 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_4 : elevenReplayComputation 1 3 0 0 254235255014432 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_5 : elevenReplayComputation 1 3 0 0 254235322123296 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_6 : elevenReplayComputation 1 3 0 0 254235324220448 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_7 : elevenReplayComputation 1 3 0 0 254235324285984 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_8 : elevenReplayComputation 1 3 0 0 254235324288032 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_9 : elevenReplayComputation 1 3 0 0 254235324288096 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_10 : elevenReplayComputation 1 3 0 0 254235389232160 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_11 : elevenReplayComputation 1 3 0 0 254235391329312 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_12 : elevenReplayComputation 1 3 0 0 254235391394848 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_13 : elevenReplayComputation 1 3 0 0 254235391396896 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_14 : elevenReplayComputation 1 3 0 0 254235391396960 1 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part10_row_15 : elevenReplayComputation 1 3 0 0 254235393426464 1 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part10_checked : light_eleven_three_m1_c0_u0_part10.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part10,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part10_row_0,light_eleven_three_m1_c0_u0_part10_row_1,light_eleven_three_m1_c0_u0_part10_row_2,light_eleven_three_m1_c0_u0_part10_row_3,light_eleven_three_m1_c0_u0_part10_row_4,light_eleven_three_m1_c0_u0_part10_row_5,light_eleven_three_m1_c0_u0_part10_row_6,light_eleven_three_m1_c0_u0_part10_row_7,light_eleven_three_m1_c0_u0_part10_row_8,light_eleven_three_m1_c0_u0_part10_row_9,light_eleven_three_m1_c0_u0_part10_row_10,light_eleven_three_m1_c0_u0_part10_row_11,light_eleven_three_m1_c0_u0_part10_row_12,light_eleven_three_m1_c0_u0_part10_row_13,light_eleven_three_m1_c0_u0_part10_row_14,light_eleven_three_m1_c0_u0_part10_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part10_checked
end Erdos151.Order67.RankTwelveSupport
