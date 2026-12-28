import FrontierVectors
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.Cap21.Replay
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem columns : vec inputs true && vec inputs false := by decide +kernel

#print axioms columns
end Erdos151.Cap21.Limit.Frontier
