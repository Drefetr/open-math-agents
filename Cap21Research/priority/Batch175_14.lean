import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid42 : table42.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid42

theorem valid43 : table43.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid43

theorem valid44 : table44.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid44


end Erdos151.Cap21.Priority
