import Tables178
import Inputs179

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid16 : table16.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid16

theorem valid17 : table17.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid17

theorem valid18 : table18.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid18

theorem valid19 : table19.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid19


end Erdos151.Cap21.Paired
