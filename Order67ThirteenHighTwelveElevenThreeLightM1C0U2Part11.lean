import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u2_part11 : List (Nat × Nat) := [
  (254235428163712, 3),
  (254235428164736, 3),
  (254235428164768, 3),
  (254235428196480, 3),
  (254235428197504, 3),
  (254235428197536, 3),
  (254235428198528, 3),
  (254235428198560, 3),
  (254235428198592, 3),
  (254235459588224, 3),
  (254235460636800, 3),
  (254235460669568, 3),
  (254235460670592, 3),
  (254235460670624, 3),
  (254235461685376, 3),
  (254235461718144, 3)]

private theorem light_eleven_three_m1_c0_u2_part11_row_0 : elevenReplayComputation 1 3 0 2 254235428163712 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_1 : elevenReplayComputation 1 3 0 2 254235428164736 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_2 : elevenReplayComputation 1 3 0 2 254235428164768 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_3 : elevenReplayComputation 1 3 0 2 254235428196480 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_4 : elevenReplayComputation 1 3 0 2 254235428197504 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_5 : elevenReplayComputation 1 3 0 2 254235428197536 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_6 : elevenReplayComputation 1 3 0 2 254235428198528 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_7 : elevenReplayComputation 1 3 0 2 254235428198560 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_8 : elevenReplayComputation 1 3 0 2 254235428198592 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_9 : elevenReplayComputation 1 3 0 2 254235459588224 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_10 : elevenReplayComputation 1 3 0 2 254235460636800 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_11 : elevenReplayComputation 1 3 0 2 254235460669568 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_12 : elevenReplayComputation 1 3 0 2 254235460670592 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_13 : elevenReplayComputation 1 3 0 2 254235460670624 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_14 : elevenReplayComputation 1 3 0 2 254235461685376 3 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u2_part11_row_15 : elevenReplayComputation 1 3 0 2 254235461718144 3 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u2_part11_checked : light_eleven_three_m1_c0_u2_part11.all (fun z => elevenReplayComputation 1 3 0 2 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u2_part11,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u2_part11_row_0,light_eleven_three_m1_c0_u2_part11_row_1,light_eleven_three_m1_c0_u2_part11_row_2,light_eleven_three_m1_c0_u2_part11_row_3,light_eleven_three_m1_c0_u2_part11_row_4,light_eleven_three_m1_c0_u2_part11_row_5,light_eleven_three_m1_c0_u2_part11_row_6,light_eleven_three_m1_c0_u2_part11_row_7,light_eleven_three_m1_c0_u2_part11_row_8,light_eleven_three_m1_c0_u2_part11_row_9,light_eleven_three_m1_c0_u2_part11_row_10,light_eleven_three_m1_c0_u2_part11_row_11,light_eleven_three_m1_c0_u2_part11_row_12,light_eleven_three_m1_c0_u2_part11_row_13,light_eleven_three_m1_c0_u2_part11_row_14,light_eleven_three_m1_c0_u2_part11_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u2_part11_checked
end Erdos151.Order67.RankTwelveSupport
