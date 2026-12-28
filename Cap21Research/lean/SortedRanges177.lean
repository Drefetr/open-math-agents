import SortedGrid177
import SixthRanges177

/-! One threshold per branch suffices. A missing endpoint means that
    even X = 0 is excluded. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit
open Erdos151.PriceCheck.Paired.Live
open Maximum (Point)
open Layers (Branch)
open Fork (Support)
open Sorted (blocked)



set_option maxHeartbeats 0
set_option maxRecDepth 131072

theorem sortedPartition177 :
    (branchKeys177 sixthEnds).Nodup ∧ (branchKeys177 sortedEnds).Nodup ∧ (branchKeys177 blocked).Nodup ∧
    (sixthEnds.filter fun p => decide (p ∈ sortedEnds)).length = 0 ∧
    (blocked.filter fun p => p.bound == 0).length = 59 ∧
    (blocked.filter fun p => 0 < p.bound).length = 48 ∧
    (Fork.choices.map fun f => (sortedEnds.filter fun p => p.flags == f).length) =
      [7,6,24,11] := by
  decide +kernel

#print axioms sortedPartition177
end Erdos151.Cap21.Paired
