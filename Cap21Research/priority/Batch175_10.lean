import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid30 : table30.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid30

theorem valid31 : table31.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid31

theorem valid32 : table32.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid32


end Erdos151.Cap21.Priority
