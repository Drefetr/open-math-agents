import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid9 : table9.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid9

theorem valid10 : table10.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid10

theorem valid11 : table11.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid11


end Erdos151.Cap21.Priority
