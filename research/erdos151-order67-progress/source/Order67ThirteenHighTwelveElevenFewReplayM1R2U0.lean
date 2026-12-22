import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private def picks : List (Nat × Nat) := [(1162219258676256, 3), (3414019072361504, 50), (3484387816539168, 50), (3486586839794720, 50), (3486655559271456, 3), (3486657706755104, 50), (3486657773863968, 50), (3486657775961120, 50), (3486657776026656, 50), (3486657776028704, 127970936677), (3486657776028768, 2047534986836)]

private theorem all_checked : picks.all (fun z => elevenGroupReplay 1 2 0 0 z.1 z.2) = true := by decide +kernel

theorem eleven_few_m1_r2_u0 {rows : List Nat} (hr : MarkedRootRows 1 2 0 0 rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows 2 0 (packMasks rows)) ((2^1-1) <<< 2) 0 tr = true := by
  apply eleven_group_covered [picks] _ _ hr
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst block
    exact all_checked

#print axioms eleven_few_m1_r2_u0
end Erdos151.Order67.RankTwelveSupport
