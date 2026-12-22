import Order67G11FlowGuide

/-! Payment proofs after 4 deletions.
Regenerate with python Order67G11FlowRender.py --write. -/
namespace Erdos151.Order67.G11Core.Flow
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Level4

def cells : Bank :=
  (.fork
 (.fork
 (.leaf ⟨4,21,21,8,20,38,104,1052⟩)
 (.leaf ⟨4,21,24,8,20,38,120,1048⟩))
 (.leaf ⟨4,21,24,8,14,38,120,1049⟩))

private def trace : Batch :=
  (.fork
 (.fork
 (.leaf (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,0⟩]))
 (.leaf (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])))
 (.leaf (.choose ⟨0,1,5,29,29⟩ [⟨0,0,17,0⟩])))

theorem valid : cells.Sound :=
  Batch.sound (d := trace) Bank.sound_nil (by decide +kernel)

end Level4

#print axioms Level4.valid
end Erdos151.Order67.G11Core.Flow
