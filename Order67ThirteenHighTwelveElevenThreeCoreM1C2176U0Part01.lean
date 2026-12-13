import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m1_c2176_u0_part1 : List (Nat × Nat) := [
  (179326799676448, 66),
  (179326799678496, 6262),
  (179326799678560, 5989),
  (181454886700064, 4),
  (181523606176800, 4),
  (181525753660448, 4),
  (181525820769312, 4),
  (181525822866464, 4),
  (181525822932000, 4),
  (181525822934048, 66),
  (181525822934112, 66),
  (181592325653536, 4),
  (181594473137184, 4),
  (181594540246048, 4),
  (181594542343200, 4),
  (181594542408736, 4)]

theorem eleven_three_m1_c2176_u0_part1_checked : eleven_three_m1_c2176_u0_part1.all (fun z => elevenGroupReplay 1 3 2176 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
