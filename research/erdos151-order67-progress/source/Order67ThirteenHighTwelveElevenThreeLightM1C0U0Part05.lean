import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part5 : List (Nat × Nat) := [
  (251965431907360, 4),
  (251965434004512, 4),
  (251965434070048, 4),
  (251965434072096, 4),
  (251965434072160, 4),
  (251965499016224, 4),
  (251965501113376, 4),
  (251965501178912, 4),
  (251965501180960, 4),
  (251965501181024, 4),
  (251965503210528, 4),
  (251965503276064, 4),
  (251965503278112, 4),
  (251965503278176, 4),
  (251965503341600, 67),
  (251965503343648, 67)]

private theorem light_eleven_three_m1_c0_u0_part5_row_0 : elevenReplayComputation 1 3 0 0 251965431907360 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_1 : elevenReplayComputation 1 3 0 0 251965434004512 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_2 : elevenReplayComputation 1 3 0 0 251965434070048 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_3 : elevenReplayComputation 1 3 0 0 251965434072096 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_4 : elevenReplayComputation 1 3 0 0 251965434072160 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_5 : elevenReplayComputation 1 3 0 0 251965499016224 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_6 : elevenReplayComputation 1 3 0 0 251965501113376 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_7 : elevenReplayComputation 1 3 0 0 251965501178912 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_8 : elevenReplayComputation 1 3 0 0 251965501180960 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_9 : elevenReplayComputation 1 3 0 0 251965501181024 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_10 : elevenReplayComputation 1 3 0 0 251965503210528 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_11 : elevenReplayComputation 1 3 0 0 251965503276064 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_12 : elevenReplayComputation 1 3 0 0 251965503278112 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_13 : elevenReplayComputation 1 3 0 0 251965503278176 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_14 : elevenReplayComputation 1 3 0 0 251965503341600 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part5_row_15 : elevenReplayComputation 1 3 0 0 251965503343648 67 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part5_checked : light_eleven_three_m1_c0_u0_part5.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part5,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part5_row_0,light_eleven_three_m1_c0_u0_part5_row_1,light_eleven_three_m1_c0_u0_part5_row_2,light_eleven_three_m1_c0_u0_part5_row_3,light_eleven_three_m1_c0_u0_part5_row_4,light_eleven_three_m1_c0_u0_part5_row_5,light_eleven_three_m1_c0_u0_part5_row_6,light_eleven_three_m1_c0_u0_part5_row_7,light_eleven_three_m1_c0_u0_part5_row_8,light_eleven_three_m1_c0_u0_part5_row_9,light_eleven_three_m1_c0_u0_part5_row_10,light_eleven_three_m1_c0_u0_part5_row_11,light_eleven_three_m1_c0_u0_part5_row_12,light_eleven_three_m1_c0_u0_part5_row_13,light_eleven_three_m1_c0_u0_part5_row_14,light_eleven_three_m1_c0_u0_part5_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part5_checked
end Erdos151.Order67.RankTwelveSupport
