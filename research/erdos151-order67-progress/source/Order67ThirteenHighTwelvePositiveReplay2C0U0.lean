import Order67ThirteenHighTwelvePositivePacked

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def marked_2_0_0_block_0 : List (Nat × Nat) := [(1162219258675200,3), (3414019072360448,50), (3484387816538112,50), (3486586839793664,50), (3486655559270400,3), (3486657706754048,50), (3486657773862912,3), (3486657775960064,3), (3486657776025600,3)]
theorem marked_2_0_0_block_0_replay : marked_2_0_0_block_0.all (fun z => positiveTraceRejected (packedCutRows 2 0 z.1) (7 <<< 2) 0 (packedSteps 10 z.2)) = true := by decide +kernel

end Erdos151.Order67.RankTwelveSupport
