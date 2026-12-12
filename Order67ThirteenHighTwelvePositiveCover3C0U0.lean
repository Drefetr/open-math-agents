import Order67ThirteenHighTwelvePositiveReplay3C0U0
import Order67ThirteenHighTwelvePositiveMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
theorem marked_3_0_0_covered {rows : List Nat} (h : PositiveRootRows 3 0 0 rows) :
  ∃ trace, positiveTraceRejected (packedCutRows 3 0 (packMasks rows)) (7 <<< 3) 0 trace = true := by
  apply positive_group_covered [marked_3_0_0_block_0, marked_3_0_0_block_1, marked_3_0_0_block_2, marked_3_0_0_block_3, marked_3_0_0_block_4, marked_3_0_0_block_5, marked_3_0_0_block_6, marked_3_0_0_block_7, marked_3_0_0_block_8, marked_3_0_0_block_9, marked_3_0_0_block_10, marked_3_0_0_block_11] _ _ h
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact marked_3_0_0_block_0_replay
    · exact marked_3_0_0_block_1_replay
    · exact marked_3_0_0_block_2_replay
    · exact marked_3_0_0_block_3_replay
    · exact marked_3_0_0_block_4_replay
    · exact marked_3_0_0_block_5_replay
    · exact marked_3_0_0_block_6_replay
    · exact marked_3_0_0_block_7_replay
    · exact marked_3_0_0_block_8_replay
    · exact marked_3_0_0_block_9_replay
    · exact marked_3_0_0_block_10_replay
    · exact marked_3_0_0_block_11_replay

#print axioms marked_3_0_0_covered
end Erdos151.Order67.RankTwelveSupport
