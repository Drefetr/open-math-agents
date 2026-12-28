import Tables176
import Inputs179

namespace Erdos151.Cap21.Reach
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid81 : table81.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid81

theorem valid82 : table82.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid82

theorem valid83 : table83.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid83


end Erdos151.Cap21.Reach
