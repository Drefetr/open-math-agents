import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m1_c0_u0_part6 : List (Nat × Nat) := [
  (251965503343712, 67),
  (251965503345696, 67),
  (251965503345760, 5989),
  (251965503345824, 357),
  (254022654133280, 4),
  (254091373610016, 4),
  (254093521093664, 4),
  (254093588202528, 4),
  (254093590299680, 4),
  (254093590365216, 66),
  (254093590367264, 66),
  (254093590367328, 357),
  (254160093086752, 4),
  (254162240570400, 4),
  (254162307679264, 4),
  (254162309776416, 4)]

private theorem light_eleven_three_m1_c0_u0_part6_row_0 : elevenReplayComputation 1 3 0 0 251965503343712 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_1 : elevenReplayComputation 1 3 0 0 251965503345696 67 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_2 : elevenReplayComputation 1 3 0 0 251965503345760 5989 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_3 : elevenReplayComputation 1 3 0 0 251965503345824 357 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_4 : elevenReplayComputation 1 3 0 0 254022654133280 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_5 : elevenReplayComputation 1 3 0 0 254091373610016 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_6 : elevenReplayComputation 1 3 0 0 254093521093664 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_7 : elevenReplayComputation 1 3 0 0 254093588202528 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_8 : elevenReplayComputation 1 3 0 0 254093590299680 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_9 : elevenReplayComputation 1 3 0 0 254093590365216 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_10 : elevenReplayComputation 1 3 0 0 254093590367264 66 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_11 : elevenReplayComputation 1 3 0 0 254093590367328 357 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_12 : elevenReplayComputation 1 3 0 0 254160093086752 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_13 : elevenReplayComputation 1 3 0 0 254162240570400 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_14 : elevenReplayComputation 1 3 0 0 254162307679264 4 = true := by decide +kernel
private theorem light_eleven_three_m1_c0_u0_part6_row_15 : elevenReplayComputation 1 3 0 0 254162309776416 4 = true := by decide +kernel

theorem light_eleven_three_m1_c0_u0_part6_checked : light_eleven_three_m1_c0_u0_part6.all (fun z => elevenReplayComputation 1 3 0 0 z.1 z.2) = true := by
  simp only [light_eleven_three_m1_c0_u0_part6,List.all_cons,List.all_nil,light_eleven_three_m1_c0_u0_part6_row_0,light_eleven_three_m1_c0_u0_part6_row_1,light_eleven_three_m1_c0_u0_part6_row_2,light_eleven_three_m1_c0_u0_part6_row_3,light_eleven_three_m1_c0_u0_part6_row_4,light_eleven_three_m1_c0_u0_part6_row_5,light_eleven_three_m1_c0_u0_part6_row_6,light_eleven_three_m1_c0_u0_part6_row_7,light_eleven_three_m1_c0_u0_part6_row_8,light_eleven_three_m1_c0_u0_part6_row_9,light_eleven_three_m1_c0_u0_part6_row_10,light_eleven_three_m1_c0_u0_part6_row_11,light_eleven_three_m1_c0_u0_part6_row_12,light_eleven_three_m1_c0_u0_part6_row_13,light_eleven_three_m1_c0_u0_part6_row_14,light_eleven_three_m1_c0_u0_part6_row_15,Bool.true_and]


#print axioms light_eleven_three_m1_c0_u0_part6_checked
end Erdos151.Order67.RankTwelveSupport
