import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m1_c2176_u0_part2 : List (Nat × Nat) := [
  (181594542410784, 4),
  (181594542410848, 66),
  (181596620620832, 4),
  (181596687729696, 4),
  (181596689826848, 4),
  (181596689892384, 4),
  (181596689894432, 4),
  (181596689894496, 4),
  (181596754838560, 4),
  (181596756935712, 4),
  (181596757001248, 4),
  (181596757003296, 4),
  (181596757003360, 4),
  (181596759032864, 67),
  (181596759098400, 67),
  (181596759100448, 67)]

theorem eleven_three_m1_c2176_u0_part2_checked : eleven_three_m1_c2176_u0_part2.all (fun z => elevenGroupReplay 1 3 2176 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
