import Inputs179
import Values179

namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid25 : sheet25.Valid inputs := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms valid25

end Erdos151.Cap21.Replay
