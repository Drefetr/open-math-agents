import Tables174
import Inputs179

namespace Erdos151.Cap21.Down
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid90 : table90.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid90

theorem valid91 : table91.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid91

theorem valid92 : table92.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid92


end Erdos151.Cap21.Down
