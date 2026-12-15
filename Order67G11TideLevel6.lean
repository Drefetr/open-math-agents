import Order67G11TideGuide

/-! Payment proofs after 6 deletions.
Regenerate with python Order67G11TideRender.py --write. -/
namespace Erdos151.Order67.G11Core.Tide
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Level6

def cells : Bank :=
  (.fork
 (.fork
 (.fork
 (.fork
 (.leaf ⟨6,21,26,8,14,43,130,954⟩)
 (.leaf ⟨6,24,25,8,8,31,99,958⟩))
 (.fork
 (.leaf ⟨6,24,27,8,8,38,94,960⟩)
 (.leaf ⟨6,22,23,8,12,29,107,955⟩)))
 (.fork
 (.fork
 (.leaf ⟨6,21,27,8,10,38,104,956⟩)
 (.leaf ⟨6,23,23,8,8,31,91,960⟩))
 (.leaf ⟨6,22,23,8,8,31,90,958⟩)))
 (.fork
 (.fork
 (.fork
 (.leaf ⟨6,22,27,8,10,43,135,954⟩)
 (.leaf ⟨6,25,25,8,8,31,100,958⟩))
 (.fork
 (.leaf ⟨6,23,25,8,8,38,95,958⟩)
 (.leaf ⟨6,22,23,8,18,29,115,951⟩)))
 (.fork
 (.fork
 (.leaf ⟨6,28,33,10,10,38,115,958⟩)
 (.leaf ⟨6,21,22,8,8,28,86,958⟩))
 (.leaf ⟨6,22,22,8,8,28,87,960⟩))))

private def trace : Batch :=
  (.fork
 (.fork
 (.fork
 (.fork
 (.leaf (.choose ⟨0,1,4,30,30⟩ [⟨0,0,18,0⟩]))
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩])))
 (.fork
 (.leaf (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩]))
 (.leaf (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,0⟩]))))
 (.fork
 (.fork
 (.leaf (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,0⟩]))
 (.leaf (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩])))
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩]))))
 (.fork
 (.fork
 (.fork
 (.leaf (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,0⟩]))
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩])))
 (.fork
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩]))
 (.leaf (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩]))))
 (.fork
 (.fork
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩]))
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩])))
 (.leaf (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩])))))

theorem valid : cells.Sound :=
  Batch.sound (d := trace) Bank.sound_nil (by decide +kernel)

end Level6

#print axioms Level6.valid
end Erdos151.Order67.G11Core.Tide
