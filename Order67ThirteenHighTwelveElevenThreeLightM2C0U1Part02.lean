import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part2 : List (Nat × Nat) := [
  (217916007057408, 10904),
  (217916007090176, 10631),
  (217916007091200, 10358),
  (217916106672128, 4),
  (217916107720704, 67),
  (217916107753472, 10631),
  (217916107754496, 10358),
  (217916110866432, 4),
  (217916110899200, 647),
  (217916110900224, 10358),
  (217916110997504, 67),
  (217916110998528, 630),
  (217916111001600, 38),
  (248560564111360, 2),
  (249660075739136, 4),
  (249694435477504, 4)]

private theorem light_eleven_three_m2_c0_u1_part2_row_0 : elevenReplayComputation 2 3 0 1 217916007057408 10904 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_1 : elevenReplayComputation 2 3 0 1 217916007090176 10631 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_2 : elevenReplayComputation 2 3 0 1 217916007091200 10358 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_3 : elevenReplayComputation 2 3 0 1 217916106672128 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_4 : elevenReplayComputation 2 3 0 1 217916107720704 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_5 : elevenReplayComputation 2 3 0 1 217916107753472 10631 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_6 : elevenReplayComputation 2 3 0 1 217916107754496 10358 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_7 : elevenReplayComputation 2 3 0 1 217916110866432 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_8 : elevenReplayComputation 2 3 0 1 217916110899200 647 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_9 : elevenReplayComputation 2 3 0 1 217916110900224 10358 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_10 : elevenReplayComputation 2 3 0 1 217916110997504 67 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_11 : elevenReplayComputation 2 3 0 1 217916110998528 630 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_12 : elevenReplayComputation 2 3 0 1 217916111001600 38 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_13 : elevenReplayComputation 2 3 0 1 248560564111360 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_14 : elevenReplayComputation 2 3 0 1 249660075739136 4 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part2_row_15 : elevenReplayComputation 2 3 0 1 249694435477504 4 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part2_checked : light_eleven_three_m2_c0_u1_part2.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part2,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part2_row_0,light_eleven_three_m2_c0_u1_part2_row_1,light_eleven_three_m2_c0_u1_part2_row_2,light_eleven_three_m2_c0_u1_part2_row_3,light_eleven_three_m2_c0_u1_part2_row_4,light_eleven_three_m2_c0_u1_part2_row_5,light_eleven_three_m2_c0_u1_part2_row_6,light_eleven_three_m2_c0_u1_part2_row_7,light_eleven_three_m2_c0_u1_part2_row_8,light_eleven_three_m2_c0_u1_part2_row_9,light_eleven_three_m2_c0_u1_part2_row_10,light_eleven_three_m2_c0_u1_part2_row_11,light_eleven_three_m2_c0_u1_part2_row_12,light_eleven_three_m2_c0_u1_part2_row_13,light_eleven_three_m2_c0_u1_part2_row_14,light_eleven_three_m2_c0_u1_part2_row_15,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part2_checked
end Erdos151.Order67.RankTwelveSupport
