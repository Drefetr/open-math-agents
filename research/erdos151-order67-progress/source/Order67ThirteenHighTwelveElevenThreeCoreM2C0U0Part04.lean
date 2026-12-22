import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m2_c0_u0_part4 : List (Nat × Nat) := [
  (251963286586368, 66),
  (251963286588416, 67),
  (251965364798464, 4),
  (251965431907328, 4),
  (251965434004480, 4),
  (251965434070016, 4),
  (251965434072064, 66),
  (251965499016192, 4),
  (251965501113344, 66),
  (251965501178880, 66),
  (251965501180928, 67),
  (251965503210496, 4),
  (251965503276032, 66),
  (251965503278080, 66),
  (251965503341568, 67),
  (251965503343616, 1074)]

theorem eleven_three_m2_c0_u0_part4_checked : eleven_three_m2_c0_u0_part4.all (fun z => elevenGroupReplay 2 3 0 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
