import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m1_c2176_u0_part0 : List (Nat × Nat) := [
  (36319351833632, 4),
  (106688096011296, 4),
  (108887119266848, 4),
  (108955838743584, 4),
  (108957986227232, 4),
  (108958053336096, 4),
  (108958055433248, 66),
  (108958055498784, 66),
  (108958055500832, 6262),
  (108958055500896, 5989),
  (177056840188960, 4),
  (179255863444512, 4),
  (179324582921248, 4),
  (179326730404896, 4),
  (179326797513760, 4),
  (179326799610912, 4)]

theorem eleven_three_m1_c2176_u0_part0_checked : eleven_three_m1_c2176_u0_part0.all (fun z => elevenGroupReplay 1 3 2176 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
