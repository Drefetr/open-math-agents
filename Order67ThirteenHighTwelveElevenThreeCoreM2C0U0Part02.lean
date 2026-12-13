import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m2_c0_u0_part2 : List (Nat × Nat) := [
  (181596689826816, 66),
  (181596689892352, 66),
  (181596689894400, 6262),
  (181596754838528, 4),
  (181596756935680, 67),
  (181596757001216, 1074),
  (181596757003264, 6262),
  (181596759032832, 4),
  (181596759098368, 391),
  (181596759100416, 6262),
  (181596759163904, 67),
  (181596759165952, 374),
  (181596759168000, 22),
  (247425584366592, 1),
  (249624607622144, 4),
  (249693327098880, 4)]

theorem eleven_three_m2_c0_u0_part2_checked : eleven_three_m2_c0_u0_part2.all (fun z => elevenGroupReplay 2 3 0 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
