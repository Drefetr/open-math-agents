import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m1_c2176_u0_part3 : List (Nat × Nat) := [
  (181596759100512, 67),
  (181596759163936, 67),
  (181596759165984, 1074),
  (181596759166048, 67),
  (181596759168032, 6262),
  (181596759168096, 5989),
  (181596759168160, 5989)]

theorem eleven_three_m1_c2176_u0_part3_checked : eleven_three_m1_c2176_u0_part3.all (fun z => elevenGroupReplay 1 3 2176 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
