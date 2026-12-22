import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m2_c2176_u0_part2 : List (Nat × Nat) := [
  (181596689826816, 4),
  (181596689892352, 4),
  (181596689894400, 4),
  (181596754838528, 4),
  (181596756935680, 4),
  (181596757001216, 4),
  (181596757003264, 4),
  (181596759032832, 67),
  (181596759098368, 67),
  (181596759100416, 67),
  (181596759163904, 23),
  (181596759165952, 374),
  (181596759168000, 22)]

theorem eleven_three_m2_c2176_u0_part2_checked : eleven_three_m2_c2176_u0_part2.all (fun z => elevenGroupReplay 2 3 2176 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
