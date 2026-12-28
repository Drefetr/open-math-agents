import Tables176
import Inputs179

namespace Erdos151.Cap21.Reach
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid72 : table72.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid72

theorem valid73 : table73.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid73

theorem valid74 : table74.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid74


end Erdos151.Cap21.Reach
