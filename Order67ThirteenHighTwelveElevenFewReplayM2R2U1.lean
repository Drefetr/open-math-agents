import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private def picks : List (Nat × Nat) := [(2324438517352448, 3), (3450338424195072, 49), (3485522796283904, 49), (3486622307911680, 49), (3486656667650048, 3), (3486657741391872, 49), (3486657774946304, 3), (3486657775994880, 49), (3486657776027648, 12293150838), (3486657776028672, 196690413413)]

private theorem all_checked : picks.all (fun z => elevenGroupReplay 2 2 0 1 z.1 z.2) = true := by decide +kernel

theorem eleven_few_m2_r2_u1 {rows : List Nat} (hr : MarkedRootRows 2 2 0 1 rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows 2 0 (packMasks rows)) ((2^2-1) <<< 2) 1 tr = true := by
  apply eleven_group_covered [picks] _ _ hr
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst block
    exact all_checked

#print axioms eleven_few_m2_r2_u1
end Erdos151.Order67.RankTwelveSupport
