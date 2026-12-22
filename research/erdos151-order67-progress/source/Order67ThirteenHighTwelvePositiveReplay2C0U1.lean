import Order67ThirteenHighTwelvePositivePacked

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def marked_2_0_1_block_0 : List (Nat × Nat) := [(2324438517350400,3), (3450338424193024,49), (3485522796281856,49), (3486622307909632,49), (3486656667648000,3), (3486657741389824,49), (3486657774944256,3), (3486657775992832,3), (3486657776025600,3)]
theorem marked_2_0_1_block_0_replay : marked_2_0_1_block_0.all (fun z => positiveTraceRejected (packedCutRows 2 0 z.1) (7 <<< 2) 1 (packedSteps 10 z.2)) = true := by decide +kernel

end Erdos151.Order67.RankTwelveSupport
