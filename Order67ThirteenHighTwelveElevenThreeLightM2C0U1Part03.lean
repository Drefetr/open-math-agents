import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part3 : List (Nat × Nat) := [
  (249695509219328, 4),
  (249695542773760, 4),
  (249695543822336, 4),
  (249695543855104, 39),
  (249695543856128, 38),
  (252958610622464, 4),
  (252992970360832, 4),
  (252994044102656, 4),
  (252994077657088, 4),
  (252994078705664, 67),
  (252994078738432, 67),
  (252994078739456, 630),
  (253096049575936, 4),
  (253097123317760, 4),
  (253097156872192, 4),
  (253097157920768, 4)]

private theorem light_eleven_three_m2_c0_u1_part3_row_0 : elevenReplayComputation 2 3 0 1 249695509219328 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_1 : elevenReplayComputation 2 3 0 1 249695542773760 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_2 : elevenReplayComputation 2 3 0 1 249695543822336 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_3 : elevenReplayComputation 2 3 0 1 249695543855104 39 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_4 : elevenReplayComputation 2 3 0 1 249695543856128 38 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_5 : elevenReplayComputation 2 3 0 1 252958610622464 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_6 : elevenReplayComputation 2 3 0 1 252992970360832 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_7 : elevenReplayComputation 2 3 0 1 252994044102656 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_8 : elevenReplayComputation 2 3 0 1 252994077657088 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_9 : elevenReplayComputation 2 3 0 1 252994078705664 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_10 : elevenReplayComputation 2 3 0 1 252994078738432 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_11 : elevenReplayComputation 2 3 0 1 252994078739456 630 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_12 : elevenReplayComputation 2 3 0 1 253096049575936 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_13 : elevenReplayComputation 2 3 0 1 253097123317760 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_14 : elevenReplayComputation 2 3 0 1 253097156872192 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part3_row_15 : elevenReplayComputation 2 3 0 1 253097157920768 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part3_checked : light_eleven_three_m2_c0_u1_part3.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part3,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part3_row_0,light_eleven_three_m2_c0_u1_part3_row_1,light_eleven_three_m2_c0_u1_part3_row_2,light_eleven_three_m2_c0_u1_part3_row_3,light_eleven_three_m2_c0_u1_part3_row_4,light_eleven_three_m2_c0_u1_part3_row_5,light_eleven_three_m2_c0_u1_part3_row_6,light_eleven_three_m2_c0_u1_part3_row_7,light_eleven_three_m2_c0_u1_part3_row_8,light_eleven_three_m2_c0_u1_part3_row_9,light_eleven_three_m2_c0_u1_part3_row_10,light_eleven_three_m2_c0_u1_part3_row_11,light_eleven_three_m2_c0_u1_part3_row_12,light_eleven_three_m2_c0_u1_part3_row_13,light_eleven_three_m2_c0_u1_part3_row_14,light_eleven_three_m2_c0_u1_part3_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part3_checked
end Erdos151.Order67.RankTwelveSupport
