import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid112 : table112.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid112

theorem valid113 : table113.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid113

theorem valid114 : table114.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid114

theorem valid115 : table115.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid115


end Erdos151.Cap21.Nested.Duo
