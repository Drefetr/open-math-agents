import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid39 : table39.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid39

theorem valid40 : table40.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid40

theorem valid41 : table41.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid41


end Erdos151.Cap21.Priority
