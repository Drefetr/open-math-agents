import Tables176
import Inputs179

namespace Erdos151.Cap21.Reach
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid87 : table87.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid87

theorem valid88 : table88.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid88

theorem valid89 : table89.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid89


end Erdos151.Cap21.Reach
