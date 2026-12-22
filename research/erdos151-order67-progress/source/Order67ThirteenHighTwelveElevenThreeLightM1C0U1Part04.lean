import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u1_part4 : List (Nat × Nat) := [
  (252958610622528, 4),
  (252992970360896, 4),
  (252994044102720, 4),
  (252994077657152, 4),
  (252994078705728, 4),
  (252994078738496, 4),
  (252994078739520, 10358),
  (252994078739552, 10085),
  (253096049576000, 4),
  (253097123317824, 4),
  (253097156872256, 4),
  (253097157920832, 4),
  (253097157953600, 4),
  (253097157954624, 4),
  (253097157954656, 10085),
  (253100344543296, 4)]

private theorem light_eleven_three_m1_c0_u1_part4_row_0 : elevenReplayComputation 1 3 0 1 252958610622528 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_1 : elevenReplayComputation 1 3 0 1 252992970360896 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_2 : elevenReplayComputation 1 3 0 1 252994044102720 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_3 : elevenReplayComputation 1 3 0 1 252994077657152 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_4 : elevenReplayComputation 1 3 0 1 252994078705728 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_5 : elevenReplayComputation 1 3 0 1 252994078738496 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_6 : elevenReplayComputation 1 3 0 1 252994078739520 10358 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_7 : elevenReplayComputation 1 3 0 1 252994078739552 10085 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_8 : elevenReplayComputation 1 3 0 1 253096049576000 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_9 : elevenReplayComputation 1 3 0 1 253097123317824 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_10 : elevenReplayComputation 1 3 0 1 253097156872256 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_11 : elevenReplayComputation 1 3 0 1 253097157920832 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_12 : elevenReplayComputation 1 3 0 1 253097157953600 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_13 : elevenReplayComputation 1 3 0 1 253097157954624 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_14 : elevenReplayComputation 1 3 0 1 253097157954656 10085 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u1_part4_row_15 : elevenReplayComputation 1 3 0 1 253100344543296 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u1_part4_checked : light_eleven_three_m1_c0_u1_part4.all (fun z => elevenReplayComputation 1 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u1_part4,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u1_part4_row_0,light_eleven_three_m1_c0_u1_part4_row_1,light_eleven_three_m1_c0_u1_part4_row_2,light_eleven_three_m1_c0_u1_part4_row_3,light_eleven_three_m1_c0_u1_part4_row_4,light_eleven_three_m1_c0_u1_part4_row_5,light_eleven_three_m1_c0_u1_part4_row_6,light_eleven_three_m1_c0_u1_part4_row_7,light_eleven_three_m1_c0_u1_part4_row_8,light_eleven_three_m1_c0_u1_part4_row_9,light_eleven_three_m1_c0_u1_part4_row_10,light_eleven_three_m1_c0_u1_part4_row_11,light_eleven_three_m1_c0_u1_part4_row_12,light_eleven_three_m1_c0_u1_part4_row_13,light_eleven_three_m1_c0_u1_part4_row_14,light_eleven_three_m1_c0_u1_part4_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u1_part4_checked
end Erdos151.Order67.RankTwelveSupport
