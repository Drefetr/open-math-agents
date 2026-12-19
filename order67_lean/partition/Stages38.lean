import order67_lean.partition.Checkpoint
import order67_lean.partition.H38

namespace Erdos151.Order67.Partition.H38

noncomputable def active28 : Table := advance table
noncomputable def overlap : Table := advance active28
noncomputable def spanning : Table := advance overlap

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private theorem activeCounts : active28.length = 714 ∧ weight active28 = 6100 := by
  decide +kernel

private theorem overlapCounts : overlap.length = 574 ∧ weight overlap = 5319 := by
  decide +kernel

private theorem spanningCounts : spanning.length = 55 ∧ weight spanning = 619 := by
  decide +kernel

theorem stages :
    active28.length = 714 ∧ weight active28 = 6100 ∧
    overlap.length = 574 ∧ weight overlap = 5319 ∧
    spanning.length = 55 ∧ weight spanning = 619 :=
  ⟨activeCounts.1,activeCounts.2,overlapCounts.1,overlapCounts.2,spanningCounts⟩

theorem charges :
    charge spanning ⟨"spanning","LINK128"⟩ = 359 ∧
    charge spanning ⟨"spanning","LINK129"⟩ = 177 ∧
    charge spanning ⟨"spanning","HOST28"⟩ = 47 ∧
    charge spanning ⟨"spanning","HOST30"⟩ = 36 := by decide +kernel

end Erdos151.Order67.Partition.H38
