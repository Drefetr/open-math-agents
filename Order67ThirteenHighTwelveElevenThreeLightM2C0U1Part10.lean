import Order67ThirteenHighTwelveElevenReplayComputation

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def light_eleven_three_m2_c0_u1_part10 : List (Nat × Nat) := [
  (254235462801408, 2),
  (254235462830080, 2),
  (254235462831104, 2),
  (254235462834176, 2),
  (254235462835200, 2)]

private theorem light_eleven_three_m2_c0_u1_part10_row_0 : elevenReplayComputation 2 3 0 1 254235462801408 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part10_row_1 : elevenReplayComputation 2 3 0 1 254235462830080 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part10_row_2 : elevenReplayComputation 2 3 0 1 254235462831104 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part10_row_3 : elevenReplayComputation 2 3 0 1 254235462834176 2 = true := by decide +kernel
private theorem light_eleven_three_m2_c0_u1_part10_row_4 : elevenReplayComputation 2 3 0 1 254235462835200 2 = true := by decide +kernel

theorem light_eleven_three_m2_c0_u1_part10_checked : light_eleven_three_m2_c0_u1_part10.all (fun z => elevenReplayComputation 2 3 0 1 z.1 z.2) = true := by
  simp only [light_eleven_three_m2_c0_u1_part10,List.all_cons,List.all_nil,light_eleven_three_m2_c0_u1_part10_row_0,light_eleven_three_m2_c0_u1_part10_row_1,light_eleven_three_m2_c0_u1_part10_row_2,light_eleven_three_m2_c0_u1_part10_row_3,light_eleven_three_m2_c0_u1_part10_row_4,Bool.true_and]


#print axioms light_eleven_three_m2_c0_u1_part10_checked
end Erdos151.Order67.RankTwelveSupport
