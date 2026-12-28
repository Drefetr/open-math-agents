import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid172 : table172.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid172

theorem valid173 : table173.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid173

theorem valid174 : table174.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid174

theorem valid175 : table175.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid175


end Erdos151.Cap21.Nested.Duo
