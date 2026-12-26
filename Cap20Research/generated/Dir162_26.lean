import Inputs162
import Values162

namespace Erdos151.Cap20.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid26 : sheet26.Valid inputs := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms valid26

end Erdos151.Cap20.Replay
