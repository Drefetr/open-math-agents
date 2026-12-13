import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def eleven_three_m2_c0_u0_part3 : List (Nat × Nat) := [
  (249695474582528, 4),
  (249695541691392, 4),
  (249695543788544, 4),
  (249695543854080, 66),
  (249695543856128, 22),
  (251823630877696, 4),
  (251892350354432, 4),
  (251894497838080, 4),
  (251894564946944, 4),
  (251894567044096, 66),
  (251894567109632, 67),
  (251894567111680, 1074),
  (251961069831168, 4),
  (251963217314816, 4),
  (251963284423680, 4),
  (251963286520832, 4)]

theorem eleven_three_m2_c0_u0_part3_checked : eleven_three_m2_c0_u0_part3.all (fun z => elevenGroupReplay 2 3 0 0 z.1 z.2) = true := by
  decide +kernel

end Erdos151.Order67.RankTwelveSupport
