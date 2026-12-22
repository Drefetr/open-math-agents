import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u2_part0 : List (Nat × Nat) := [
  (145277407334400, 3),
  (180461779423232, 3),
  (181561291051008, 4),
  (181595650789376, 4),
  (181596724531200, 4),
  (181596758085632, 4),
  (181596759134208, 4),
  (181596759166976, 55),
  (181596759168000, 54),
  (215646151512064, 3),
  (216745663139840, 4),
  (216780022878208, 4),
  (216781096620032, 4),
  (216781130174464, 4),
  (216781131223040, 920),
  (216781131255808, 903)]

private theorem light_eleven_three_m2_c0_u2_part0_row_0 : elevenReplayComputation 2 3 0 2 145277407334400 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_1 : elevenReplayComputation 2 3 0 2 180461779423232 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_2 : elevenReplayComputation 2 3 0 2 181561291051008 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_3 : elevenReplayComputation 2 3 0 2 181595650789376 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_4 : elevenReplayComputation 2 3 0 2 181596724531200 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_5 : elevenReplayComputation 2 3 0 2 181596758085632 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_6 : elevenReplayComputation 2 3 0 2 181596759134208 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_7 : elevenReplayComputation 2 3 0 2 181596759166976 55 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_8 : elevenReplayComputation 2 3 0 2 181596759168000 54 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_9 : elevenReplayComputation 2 3 0 2 215646151512064 3 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_10 : elevenReplayComputation 2 3 0 2 216745663139840 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_11 : elevenReplayComputation 2 3 0 2 216780022878208 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_12 : elevenReplayComputation 2 3 0 2 216781096620032 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_13 : elevenReplayComputation 2 3 0 2 216781130174464 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_14 : elevenReplayComputation 2 3 0 2 216781131223040 920 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u2_part0_row_15 : elevenReplayComputation 2 3 0 2 216781131255808 903 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u2_part0_checked : light_eleven_three_m2_c0_u2_part0.all (fun z => elevenReplayComputation 2 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u2_part0,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u2_part0_row_0,light_eleven_three_m2_c0_u2_part0_row_1,light_eleven_three_m2_c0_u2_part0_row_2,light_eleven_three_m2_c0_u2_part0_row_3,light_eleven_three_m2_c0_u2_part0_row_4,light_eleven_three_m2_c0_u2_part0_row_5,light_eleven_three_m2_c0_u2_part0_row_6,light_eleven_three_m2_c0_u2_part0_row_7,light_eleven_three_m2_c0_u2_part0_row_8,light_eleven_three_m2_c0_u2_part0_row_9,light_eleven_three_m2_c0_u2_part0_row_10,light_eleven_three_m2_c0_u2_part0_row_11,light_eleven_three_m2_c0_u2_part0_row_12,light_eleven_three_m2_c0_u2_part0_row_13,light_eleven_three_m2_c0_u2_part0_row_14,light_eleven_three_m2_c0_u2_part0_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u2_part0_checked
end Erdos151.Order67.RankTwelveSupport
