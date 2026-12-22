import Order67ThirteenHighTwelveGradeElevenMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

private def picks : List (Nat × Nat) := [(2324438517352512, 3), (3450338424195136, 49), (3485522796283968, 49), (3486622307911744, 49), (3486656667650112, 3), (3486657741391936, 49), (3486657774946368, 49), (3486657775994944, 49), (3486657776027712, 49), (3486657776028736, 196690413413), (3486657776028768, 3147046614612)]

private theorem all_checked : picks.all (fun z => elevenGroupReplay 1 2 0 1 z.1 z.2) = true := by decide +kernel

theorem eleven_few_m1_r2_u1 {rows : List Nat} (hr : MarkedRootRows 1 2 0 1 rows) :
    ∃ tr, gradeElevenTraceRejected (packedCutRows 2 0 (packMasks rows)) ((2^1-1) <<< 2) 1 tr = true := by
  apply eleven_group_covered [picks] _ _ hr
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst block
    exact all_checked

#print axioms eleven_few_m1_r2_u1
end Erdos151.Order67.RankTwelveSupport
