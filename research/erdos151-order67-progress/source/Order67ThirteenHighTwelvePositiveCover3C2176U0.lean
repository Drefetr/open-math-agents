import Order67ThirteenHighTwelvePositiveReplay3C2176U0
import Order67ThirteenHighTwelvePositiveMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
theorem marked_3_2176_0_covered {rows : List Nat} (h : PositiveRootRows 3 2176 0 rows) :
  ∃ trace, positiveTraceRejected (packedCutRows 3 2176 (packMasks rows)) (7 <<< 3) 0 trace = true := by
  apply positive_group_covered [marked_3_2176_0_block_0, marked_3_2176_0_block_1, marked_3_2176_0_block_2, marked_3_2176_0_block_3] _ _ h
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact marked_3_2176_0_block_0_replay
    · exact marked_3_2176_0_block_1_replay
    · exact marked_3_2176_0_block_2_replay
    · exact marked_3_2176_0_block_3_replay

#print axioms marked_3_2176_0_covered
end Erdos151.Order67.RankTwelveSupport
