import Order67ThirteenHighTwelvePositiveReplay2C0U0
import Order67ThirteenHighTwelvePositiveMenus

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000
theorem marked_2_0_0_covered {rows : List Nat} (h : PositiveRootRows 2 0 0 rows) :
  ∃ trace, positiveTraceRejected (packedCutRows 2 0 (packMasks rows)) (7 <<< 2) 0 trace = true := by
  apply positive_group_covered [marked_2_0_0_block_0] _ _ h
  · decide +kernel
  · intro block hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    subst block
    exact marked_2_0_0_block_0_replay

#print axioms marked_2_0_0_covered
end Erdos151.Order67.RankTwelveSupport
