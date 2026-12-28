import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid120 : table120.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid120

theorem valid121 : table121.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid121

theorem valid122 : table122.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid122

theorem valid123 : table123.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid123


end Erdos151.Cap21.Nested.Duo
