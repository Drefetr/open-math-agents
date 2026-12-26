import PriceInputs
import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid55 : sheet55.Valid inputs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.mem_of_getElem? (l := bids147) (i := 54) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms valid55

end Erdos151.PriceCheck.Replay
