import Tables176
import Inputs179

namespace Erdos151.Cap21.Reach
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid63 : table63.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid63

theorem valid64 : table64.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid64

theorem valid65 : table65.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid65


end Erdos151.Cap21.Reach
