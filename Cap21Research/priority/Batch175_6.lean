import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid18 : table18.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid18

theorem valid19 : table19.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid19

theorem valid20 : table20.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid20


end Erdos151.Cap21.Priority
