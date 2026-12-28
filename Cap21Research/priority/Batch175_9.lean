import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid27 : table27.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid27

theorem valid28 : table28.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid28

theorem valid29 : table29.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid29


end Erdos151.Cap21.Priority
