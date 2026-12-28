import Tables176
import Inputs179

namespace Erdos151.Cap21.Reach
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid54 : table54.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid54

theorem valid55 : table55.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid55

theorem valid56 : table56.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid56


end Erdos151.Cap21.Reach
