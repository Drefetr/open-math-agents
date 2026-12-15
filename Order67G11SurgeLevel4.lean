import Order67G11SurgeStart

/-! Payment proofs after 4 deletions.
Regenerate with python Order67G11SurgeRender.py --write. -/
namespace Erdos151.Order67.G11Core.Surge
open Tide
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Level4

def cells : Bank :=
  (.fork
 (.fork
 (.fork
 (.fork
 (.fork
 (.fork
 (.leaf ⟨4,21,28,8,12,42,87,1054⟩)
 (.leaf ⟨4,21,21,8,18,42,103,1052⟩))
 (.leaf ⟨4,21,28,8,14,42,78,1055⟩))
 (.fork
 (.leaf ⟨4,21,24,8,14,42,66,1058⟩)
 (.leaf ⟨4,25,28,8,16,42,78,1052⟩)))
 (.fork
 (.fork
 (.leaf ⟨4,25,28,8,14,42,82,1056⟩)
 (.leaf ⟨4,21,29,8,16,42,78,1051⟩))
 (.fork
 (.leaf ⟨4,23,34,8,14,42,109,1052⟩)
 (.leaf ⟨4,25,26,8,8,42,74,1060⟩))))
 (.fork
 (.fork
 (.fork
 (.fork
 (.leaf ⟨4,21,27,8,14,42,83,1056⟩)
 (.leaf ⟨4,21,29,8,18,42,145,1048⟩))
 (.leaf ⟨4,21,28,8,14,42,61,1059⟩))
 (.fork
 (.leaf ⟨4,22,27,8,10,42,64,1060⟩)
 (.leaf ⟨4,24,24,8,10,42,70,1060⟩)))
 (.fork
 (.fork
 (.leaf ⟨4,21,27,8,14,42,87,1054⟩)
 (.leaf ⟨4,23,28,8,14,42,65,1059⟩))
 (.fork
 (.leaf ⟨4,29,30,10,16,42,105,1056⟩)
 (.leaf ⟨4,24,24,8,8,42,74,1058⟩)))))
 (.fork
 (.fork
 (.fork
 (.fork
 (.fork
 (.leaf ⟨4,24,28,8,14,42,99,1054⟩)
 (.leaf ⟨4,29,38,10,14,42,190,1049⟩))
 (.leaf ⟨4,21,28,8,14,42,66,1057⟩))
 (.fork
 (.leaf ⟨4,21,21,8,16,42,72,1056⟩)
 (.leaf ⟨4,23,26,8,8,42,70,1058⟩)))
 (.fork
 (.fork
 (.leaf ⟨4,21,28,8,14,42,104,1052⟩)
 (.leaf ⟨4,29,33,10,10,42,69,1055⟩))
 (.fork
 (.leaf ⟨4,21,28,8,14,42,140,1050⟩)
 (.leaf ⟨4,25,25,8,14,42,74,1058⟩))))
 (.fork
 (.fork
 (.fork
 (.fork
 (.leaf ⟨4,30,38,10,14,42,87,1059⟩)
 (.leaf ⟨4,30,30,10,18,42,111,1048⟩))
 (.leaf ⟨4,30,38,10,16,42,78,1051⟩))
 (.fork
 (.leaf ⟨4,30,38,10,12,42,104,1052⟩)
 (.leaf ⟨4,23,24,8,12,42,95,1054⟩)))
 (.fork
 (.fork
 (.leaf ⟨4,21,27,8,16,42,79,1052⟩)
 (.leaf ⟨4,24,27,8,14,42,70,1058⟩))
 (.fork
 (.leaf ⟨4,30,38,10,14,42,172,1050⟩)
 (.leaf ⟨4,26,27,8,14,42,74,1060⟩))))))

private def trace : Batch :=
  (.fork
 (.fork
 (.fork
 (.fork
 (.fork
 (.fork
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩]))
 (.leaf (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,0⟩])))
 (.leaf (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩])))
 (.fork
 (.leaf (.choose ⟨0,5,2,40,40⟩ [⟨0,0,26,0⟩]))
 (.leaf (.excess 14
 (.choose ⟨0,1,0,30,27⟩ [⟨0,0,20,0⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,0⟩])))))
 (.fork
 (.fork
 (.leaf (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩]))
 (.leaf (.excess 14
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,0⟩]))))
 (.fork
 (.leaf (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,0⟩]))
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩])))))
 (.fork
 (.fork
 (.fork
 (.fork
 (.leaf (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩]))
 (.leaf (.choose ⟨1,0,0,25,25⟩ [⟨0,0,16,0⟩])))
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩])))
 (.fork
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩]))
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩]))))
 (.fork
 (.fork
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩]))
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩])))
 (.fork
 (.leaf (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩]))
 (.leaf (.choose ⟨0,5,2,40,40⟩ [⟨0,0,26,0⟩]))))))
 (.fork
 (.fork
 (.fork
 (.fork
 (.fork
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩]))
 (.leaf (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,0⟩])))
 (.leaf (.choose ⟨0,5,2,40,40⟩ [⟨0,0,26,0⟩])))
 (.fork
 (.leaf (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩]))
 (.leaf (.choose ⟨0,4,1,37,37⟩ [⟨0,0,26,0⟩]))))
 (.fork
 (.fork
 (.leaf (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,0⟩]))
 (.leaf (.choose ⟨1,0,0,25,25⟩ [⟨0,0,24,0⟩])))
 (.fork
 (.leaf (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,0⟩]))
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩])))))
 (.fork
 (.fork
 (.fork
 (.fork
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩]))
 (.leaf (.choose ⟨2,0,0,25,25⟩ [⟨0,0,16,0⟩])))
 (.leaf (.excess 14
 (.choose ⟨0,1,0,29,27⟩ [⟨0,0,24,0⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,0⟩]))))
 (.fork
 (.leaf (.choose ⟨0,1,0,30,30⟩ [⟨0,0,20,0⟩]))
 (.leaf (.choose ⟨0,2,1,33,33⟩ [⟨0,0,22,0⟩]))))
 (.fork
 (.fork
 (.leaf (.excess 14
 (.choose ⟨0,1,0,29,29⟩ [⟨0,0,24,0⟩])
 (.choose ⟨0,1,5,25,25⟩ [⟨1,1,20,0⟩])))
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩])))
 (.fork
 (.leaf (.choose ⟨0,1,5,30,30⟩ [⟨0,0,18,0⟩]))
 (.leaf (.choose ⟨0,1,0,28,28⟩ [⟨0,0,28,0⟩])))))))

theorem valid : cells.Sound :=
  Batch.sound (d := trace) Bank.sound_nil (by decide +kernel)

end Level4

#print axioms Level4.valid
end Erdos151.Order67.G11Core.Surge
