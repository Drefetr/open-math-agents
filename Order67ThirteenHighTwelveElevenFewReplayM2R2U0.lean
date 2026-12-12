import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private def picks : List (Nat × Nat) := [(1162219258676224, 3), (3414019072361472, 50), (3484387816539136, 50), (3486586839794688, 50), (3486655559271424, 3), (3486657706755072, 50), (3486657773863936, 3), (3486657775961088, 50), (3486657776026624, 7998183542), (3486657776028672, 127970936677)]

private theorem all_checked : picks.all (fun z => elevenGroupReplay 2 2 0 0 z.1 z.2) = true := by decide +kernel

theorem eleven_few_m2_r2_u0 {rows : List Nat} (hr : MarkedRootRows 2 2 0 0 rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows 2 0 (packMasks rows)) ((2^2-1) <<< 2) 0 tr = true := by
  apply eleven_group_covered [picks] _ _ hr
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst block
    exact all_checked

#print axioms eleven_few_m2_r2_u0
end Erdos151.Order67.RankTwelveSupport
