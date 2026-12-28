import Tables174
import Inputs179

namespace Erdos151.Cap21.Down
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid102 : table102.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid102

theorem valid103 : table103.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid103

theorem valid104 : table104.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid104


end Erdos151.Cap21.Down
