import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part9 : List (Nat × Nat) := [
  (254234249463872, 4),
  (254234250512448, 4),
  (254234250545216, 4),
  (254234250546240, 38),
  (254234250546272, 37),
  (254234350127168, 4),
  (254234351175744, 4),
  (254234351208512, 4),
  (254234351209536, 4),
  (254234351209568, 37),
  (254234354321472, 4),
  (254234354354240, 4),
  (254234354355264, 4),
  (254234354355296, 4),
  (254234354452544, 67),
  (254234354453568, 67)]

private theorem light_eleven_three_m1_c0_u1_part9_row_0 : elevenReplayComputation 1 3 0 1 254234249463872 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_1 : elevenReplayComputation 1 3 0 1 254234250512448 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_2 : elevenReplayComputation 1 3 0 1 254234250545216 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_3 : elevenReplayComputation 1 3 0 1 254234250546240 38 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_4 : elevenReplayComputation 1 3 0 1 254234250546272 37 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_5 : elevenReplayComputation 1 3 0 1 254234350127168 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_6 : elevenReplayComputation 1 3 0 1 254234351175744 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_7 : elevenReplayComputation 1 3 0 1 254234351208512 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_8 : elevenReplayComputation 1 3 0 1 254234351209536 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_9 : elevenReplayComputation 1 3 0 1 254234351209568 37 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_10 : elevenReplayComputation 1 3 0 1 254234354321472 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_11 : elevenReplayComputation 1 3 0 1 254234354354240 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_12 : elevenReplayComputation 1 3 0 1 254234354355264 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_13 : elevenReplayComputation 1 3 0 1 254234354355296 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_14 : elevenReplayComputation 1 3 0 1 254234354452544 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part9_row_15 : elevenReplayComputation 1 3 0 1 254234354453568 67 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part9_checked : light_eleven_three_m1_c0_u1_part9.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part9,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part9_row_0,light_eleven_three_m1_c0_u1_part9_row_1,light_eleven_three_m1_c0_u1_part9_row_2,light_eleven_three_m1_c0_u1_part9_row_3,light_eleven_three_m1_c0_u1_part9_row_4,light_eleven_three_m1_c0_u1_part9_row_5,light_eleven_three_m1_c0_u1_part9_row_6,light_eleven_three_m1_c0_u1_part9_row_7,light_eleven_three_m1_c0_u1_part9_row_8,light_eleven_three_m1_c0_u1_part9_row_9,light_eleven_three_m1_c0_u1_part9_row_10,light_eleven_three_m1_c0_u1_part9_row_11,light_eleven_three_m1_c0_u1_part9_row_12,light_eleven_three_m1_c0_u1_part9_row_13,light_eleven_three_m1_c0_u1_part9_row_14,light_eleven_three_m1_c0_u1_part9_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part9_checked
end Erdos151.Order67.RankTwelveSupport
