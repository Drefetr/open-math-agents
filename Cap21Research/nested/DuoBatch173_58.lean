import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid232 : table232.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid232

theorem valid233 : table233.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid233


end Erdos151.Cap21.Nested.Duo
