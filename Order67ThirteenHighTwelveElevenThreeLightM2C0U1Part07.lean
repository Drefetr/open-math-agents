import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part7 : List (Nat × Nat) := [
  (254231029286912, 2),
  (254231029319680, 2),
  (254231029320704, 2),
  (254234215909376, 2),
  (254234249463808, 2),
  (254234250512384, 2),
  (254234250545152, 2),
  (254234250546176, 2),
  (254234350127104, 2),
  (254234351175680, 2),
  (254234351208448, 2),
  (254234351209472, 2),
  (254234354321408, 2),
  (254234354354176, 2),
  (254234354355200, 2),
  (254234354452480, 2)]

private theorem light_eleven_three_m2_c0_u1_part7_row_0 : elevenReplayComputation 2 3 0 1 254231029286912 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_1 : elevenReplayComputation 2 3 0 1 254231029319680 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_2 : elevenReplayComputation 2 3 0 1 254231029320704 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_3 : elevenReplayComputation 2 3 0 1 254234215909376 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_4 : elevenReplayComputation 2 3 0 1 254234249463808 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_5 : elevenReplayComputation 2 3 0 1 254234250512384 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_6 : elevenReplayComputation 2 3 0 1 254234250545152 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_7 : elevenReplayComputation 2 3 0 1 254234250546176 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_8 : elevenReplayComputation 2 3 0 1 254234350127104 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_9 : elevenReplayComputation 2 3 0 1 254234351175680 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_10 : elevenReplayComputation 2 3 0 1 254234351208448 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_11 : elevenReplayComputation 2 3 0 1 254234351209472 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_12 : elevenReplayComputation 2 3 0 1 254234354321408 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_13 : elevenReplayComputation 2 3 0 1 254234354354176 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_14 : elevenReplayComputation 2 3 0 1 254234354355200 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part7_row_15 : elevenReplayComputation 2 3 0 1 254234354452480 2 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part7_checked : light_eleven_three_m2_c0_u1_part7.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part7,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part7_row_0,light_eleven_three_m2_c0_u1_part7_row_1,light_eleven_three_m2_c0_u1_part7_row_2,light_eleven_three_m2_c0_u1_part7_row_3,light_eleven_three_m2_c0_u1_part7_row_4,light_eleven_three_m2_c0_u1_part7_row_5,light_eleven_three_m2_c0_u1_part7_row_6,light_eleven_three_m2_c0_u1_part7_row_7,light_eleven_three_m2_c0_u1_part7_row_8,light_eleven_three_m2_c0_u1_part7_row_9,light_eleven_three_m2_c0_u1_part7_row_10,light_eleven_three_m2_c0_u1_part7_row_11,light_eleven_three_m2_c0_u1_part7_row_12,light_eleven_three_m2_c0_u1_part7_row_13,light_eleven_three_m2_c0_u1_part7_row_14,light_eleven_three_m2_c0_u1_part7_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part7_checked
end Erdos151.Order67.RankTwelveSupport
