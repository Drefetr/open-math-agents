import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part3 : List (Nat × Nat) := [
  (217916110900320, 4),
  (217916110997568, 67),
  (217916110998592, 67),
  (217916110998624, 67),
  (217916111001664, 67),
  (217916111001696, 10085),
  (217916111001792, 10085),
  (248560564111424, 4),
  (249660075739200, 4),
  (249694435477568, 4),
  (249695509219392, 4),
  (249695542773824, 4),
  (249695543822400, 4),
  (249695543855168, 647),
  (249695543856192, 630),
  (249695543856224, 613)]

private theorem light_eleven_three_m1_c0_u1_part3_row_0 : elevenReplayComputation 1 3 0 1 217916110900320 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_1 : elevenReplayComputation 1 3 0 1 217916110997568 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_2 : elevenReplayComputation 1 3 0 1 217916110998592 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_3 : elevenReplayComputation 1 3 0 1 217916110998624 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_4 : elevenReplayComputation 1 3 0 1 217916111001664 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_5 : elevenReplayComputation 1 3 0 1 217916111001696 10085 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_6 : elevenReplayComputation 1 3 0 1 217916111001792 10085 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_7 : elevenReplayComputation 1 3 0 1 248560564111424 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_8 : elevenReplayComputation 1 3 0 1 249660075739200 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_9 : elevenReplayComputation 1 3 0 1 249694435477568 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_10 : elevenReplayComputation 1 3 0 1 249695509219392 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_11 : elevenReplayComputation 1 3 0 1 249695542773824 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_12 : elevenReplayComputation 1 3 0 1 249695543822400 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_13 : elevenReplayComputation 1 3 0 1 249695543855168 647 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_14 : elevenReplayComputation 1 3 0 1 249695543856192 630 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part3_row_15 : elevenReplayComputation 1 3 0 1 249695543856224 613 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part3_checked : light_eleven_three_m1_c0_u1_part3.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part3,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part3_row_0,light_eleven_three_m1_c0_u1_part3_row_1,light_eleven_three_m1_c0_u1_part3_row_2,light_eleven_three_m1_c0_u1_part3_row_3,light_eleven_three_m1_c0_u1_part3_row_4,light_eleven_three_m1_c0_u1_part3_row_5,light_eleven_three_m1_c0_u1_part3_row_6,light_eleven_three_m1_c0_u1_part3_row_7,light_eleven_three_m1_c0_u1_part3_row_8,light_eleven_three_m1_c0_u1_part3_row_9,light_eleven_three_m1_c0_u1_part3_row_10,light_eleven_three_m1_c0_u1_part3_row_11,light_eleven_three_m1_c0_u1_part3_row_12,light_eleven_three_m1_c0_u1_part3_row_13,light_eleven_three_m1_c0_u1_part3_row_14,light_eleven_three_m1_c0_u1_part3_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part3_checked
end Erdos151.Order67.RankTwelveSupport
