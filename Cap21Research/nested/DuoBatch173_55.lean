import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid220 : table220.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid220

theorem valid221 : table221.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid221

theorem valid222 : table222.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid222

theorem valid223 : table223.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid223


end Erdos151.Cap21.Nested.Duo
