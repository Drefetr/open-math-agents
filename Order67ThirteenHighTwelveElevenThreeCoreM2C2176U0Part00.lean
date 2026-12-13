import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m2_c2176_u0_part0 : List (Nat × Nat) := [
  (36319351833600, 1),
  (106688096011264, 1),
  (108887119266816, 4),
  (108955838743552, 4),
  (108957986227200, 4),
  (108958053336064, 4),
  (108958055433216, 66),
  (108958055498752, 23),
  (108958055500800, 22),
  (177056840188928, 1),
  (179255863444480, 4),
  (179324582921216, 4),
  (179326730404864, 4),
  (179326797513728, 4),
  (179326799610880, 4),
  (179326799676416, 66)]

theorem eleven_three_m2_c2176_u0_part0_checked : eleven_three_m2_c2176_u0_part0.all (fun z => elevenGroupReplay 2 3 2176 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
