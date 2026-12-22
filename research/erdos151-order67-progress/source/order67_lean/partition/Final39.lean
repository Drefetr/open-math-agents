import order67_lean.partition.Checkpoint
import order67_lean.partition.H39

namespace Erdos151.Order67.Partition.H39

noncomputable def through125 : Table := advance table
noncomputable def through126 : Table := advance through125

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem last :
    through125.length = 142 ∧ weight through125 = 1394 ∧
    through126.length = 78 ∧ weight through126 = 702 := by decide +kernel

theorem charges :
    charge through125 ⟨"","H39-M126"⟩ = 692 ∧
    charge through125 ⟨"","H39-Y127"⟩ = 202 ∧
    charge through125 ⟨"","H39-Y128"⟩ = 272 ∧
    charge through125 ⟨"","H39-Y129"⟩ = 228 := by decide +kernel

end Erdos151.Order67.Partition.H39
