import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid6 : table6.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid6

theorem valid7 : table7.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid7

theorem valid8 : table8.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid8


end Erdos151.Cap21.Priority
