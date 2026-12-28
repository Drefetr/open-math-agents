import Tables177
import Inputs179

namespace Erdos151.Cap21.Capped
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid92 : table92.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid92

theorem valid93 : table93.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid93

theorem valid94 : table94.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid94

theorem valid95 : table95.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid95


end Erdos151.Cap21.Capped
