import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part0 : List (Nat × Nat) := [
  (145277407334528, 4),
  (180461779423360, 4),
  (181561291051136, 4),
  (181595650789504, 4),
  (181596724531328, 4),
  (181596758085760, 4),
  (181596759134336, 4),
  (181596759167104, 14727),
  (181596759168128, 14454),
  (181596759168160, 14181),
  (215646151512192, 4),
  (216745663139968, 4),
  (216780022878336, 4),
  (216781096620160, 4),
  (216781130174592, 4),
  (216781131223168, 4)]

private theorem light_eleven_three_m1_c0_u2_part0_row_0 : elevenReplayComputation 1 3 0 2 145277407334528 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_1 : elevenReplayComputation 1 3 0 2 180461779423360 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_2 : elevenReplayComputation 1 3 0 2 181561291051136 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_3 : elevenReplayComputation 1 3 0 2 181595650789504 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_4 : elevenReplayComputation 1 3 0 2 181596724531328 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_5 : elevenReplayComputation 1 3 0 2 181596758085760 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_6 : elevenReplayComputation 1 3 0 2 181596759134336 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_7 : elevenReplayComputation 1 3 0 2 181596759167104 14727 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_8 : elevenReplayComputation 1 3 0 2 181596759168128 14454 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_9 : elevenReplayComputation 1 3 0 2 181596759168160 14181 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_10 : elevenReplayComputation 1 3 0 2 215646151512192 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_11 : elevenReplayComputation 1 3 0 2 216745663139968 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_12 : elevenReplayComputation 1 3 0 2 216780022878336 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_13 : elevenReplayComputation 1 3 0 2 216781096620160 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_14 : elevenReplayComputation 1 3 0 2 216781130174592 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part0_row_15 : elevenReplayComputation 1 3 0 2 216781131223168 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part0_checked : light_eleven_three_m1_c0_u2_part0.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part0,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part0_row_0,light_eleven_three_m1_c0_u2_part0_row_1,light_eleven_three_m1_c0_u2_part0_row_2,light_eleven_three_m1_c0_u2_part0_row_3,light_eleven_three_m1_c0_u2_part0_row_4,light_eleven_three_m1_c0_u2_part0_row_5,light_eleven_three_m1_c0_u2_part0_row_6,light_eleven_three_m1_c0_u2_part0_row_7,light_eleven_three_m1_c0_u2_part0_row_8,light_eleven_three_m1_c0_u2_part0_row_9,light_eleven_three_m1_c0_u2_part0_row_10,light_eleven_three_m1_c0_u2_part0_row_11,light_eleven_three_m1_c0_u2_part0_row_12,light_eleven_three_m1_c0_u2_part0_row_13,light_eleven_three_m1_c0_u2_part0_row_14,light_eleven_three_m1_c0_u2_part0_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part0_checked
end Erdos151.Order67.RankTwelveSupport
