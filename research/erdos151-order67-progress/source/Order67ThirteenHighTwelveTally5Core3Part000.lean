import Order67ThirteenHighTwelveTally5Core3Menu

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_3_node0 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 4 0 2 0 ⟨0,0,0,0,0⟩ [0,0,0,0] = true := by
  decide +kernel

theorem tally_5_3_node1 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 3 1 2 2 ⟨2,0,0,0,0⟩ [1,1,0,0,0] = true := by
  decide +kernel

theorem tally_5_3_node2 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 3 2 2 2 ⟨1,1,0,0,0⟩ [2,1,0,0,0] = true := by
  decide +kernel

theorem tally_5_3_node3 : tallyRows 5 8915072 tally_5_3_found tally_5_3_menu 3 3 1 1 ⟨2,1,0,0,0⟩ [3,1,0,0,0] = true := by
  decide +kernel
end Erdos151.Order67.RankTwelveSupport
