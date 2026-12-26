import PriceInputs
import PriceValues

namespace Erdos151.PriceCheck.Replay
open Erdos151.Cap19
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid52 : sheet52.Valid inputs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.mem_of_getElem? (l := bids147) (i := 51) (by rfl)
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms valid52

end Erdos151.PriceCheck.Replay
