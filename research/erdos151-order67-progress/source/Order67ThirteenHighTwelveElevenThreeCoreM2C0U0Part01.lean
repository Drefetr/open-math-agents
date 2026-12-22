import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m2_c0_u0_part1 : List (Nat × Nat) := [
  (179326799678464, 374),
  (181454886700032, 4),
  (181523606176768, 4),
  (181525753660416, 66),
  (181525820769280, 66),
  (181525822866432, 67),
  (181525822931968, 1074),
  (181525822934016, 6262),
  (181592325653504, 4),
  (181594473137152, 4),
  (181594540246016, 66),
  (181594542343168, 66),
  (181594542408704, 67),
  (181594542410752, 1074),
  (181596620620800, 4),
  (181596687729664, 4)]

theorem eleven_three_m2_c0_u0_part1_checked : eleven_three_m2_c0_u0_part1.all (fun z => elevenGroupReplay 2 3 0 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
