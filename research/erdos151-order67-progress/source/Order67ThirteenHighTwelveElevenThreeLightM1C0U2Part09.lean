import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part9 : List (Nat × Nat) := [
  (254234318737536, 4),
  (254234319786112, 4),
  (254234319818880, 4),
  (254234319819904, 54),
  (254234319819936, 53),
  (254234352291968, 4),
  (254234353340544, 4),
  (254234353373312, 4),
  (254234353374336, 4),
  (254234353374368, 53),
  (254234354389120, 4),
  (254234354421888, 4),
  (254234354422912, 4),
  (254234354422944, 4),
  (254234354454656, 55),
  (254234354455680, 54)]

private theorem light_eleven_three_m1_c0_u2_part9_row_0 : elevenReplayComputation 1 3 0 2 254234318737536 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_1 : elevenReplayComputation 1 3 0 2 254234319786112 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_2 : elevenReplayComputation 1 3 0 2 254234319818880 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_3 : elevenReplayComputation 1 3 0 2 254234319819904 54 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_4 : elevenReplayComputation 1 3 0 2 254234319819936 53 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_5 : elevenReplayComputation 1 3 0 2 254234352291968 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_6 : elevenReplayComputation 1 3 0 2 254234353340544 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_7 : elevenReplayComputation 1 3 0 2 254234353373312 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_8 : elevenReplayComputation 1 3 0 2 254234353374336 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_9 : elevenReplayComputation 1 3 0 2 254234353374368 53 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_10 : elevenReplayComputation 1 3 0 2 254234354389120 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_11 : elevenReplayComputation 1 3 0 2 254234354421888 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_12 : elevenReplayComputation 1 3 0 2 254234354422912 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_13 : elevenReplayComputation 1 3 0 2 254234354422944 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_14 : elevenReplayComputation 1 3 0 2 254234354454656 55 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part9_row_15 : elevenReplayComputation 1 3 0 2 254234354455680 54 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part9_checked : light_eleven_three_m1_c0_u2_part9.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part9,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part9_row_0,light_eleven_three_m1_c0_u2_part9_row_1,light_eleven_three_m1_c0_u2_part9_row_2,light_eleven_three_m1_c0_u2_part9_row_3,light_eleven_three_m1_c0_u2_part9_row_4,light_eleven_three_m1_c0_u2_part9_row_5,light_eleven_three_m1_c0_u2_part9_row_6,light_eleven_three_m1_c0_u2_part9_row_7,light_eleven_three_m1_c0_u2_part9_row_8,light_eleven_three_m1_c0_u2_part9_row_9,light_eleven_three_m1_c0_u2_part9_row_10,light_eleven_three_m1_c0_u2_part9_row_11,light_eleven_three_m1_c0_u2_part9_row_12,light_eleven_three_m1_c0_u2_part9_row_13,light_eleven_three_m1_c0_u2_part9_row_14,light_eleven_three_m1_c0_u2_part9_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part9_checked
end Erdos151.Order67.RankTwelveSupport
