import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid15 : table15.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid15

theorem valid16 : table16.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid16

theorem valid17 : table17.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid17


end Erdos151.Cap21.Priority
