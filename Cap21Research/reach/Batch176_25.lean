import Tables176
import Inputs179

namespace Erdos151.Cap21.Reach
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid75 : table75.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid75

theorem valid76 : table76.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid76

theorem valid77 : table77.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid77


end Erdos151.Cap21.Reach
