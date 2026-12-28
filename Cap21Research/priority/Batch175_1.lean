import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid3 : table3.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid3

theorem valid4 : table4.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid4

theorem valid5 : table5.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid5


end Erdos151.Cap21.Priority
