import Tables174
import Inputs179

namespace Erdos151.Cap21.Down
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid99 : table99.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid99

theorem valid100 : table100.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid100

theorem valid101 : table101.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid101


end Erdos151.Cap21.Down
