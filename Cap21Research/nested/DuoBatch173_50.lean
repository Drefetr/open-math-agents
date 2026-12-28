import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid200 : table200.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid200

theorem valid201 : table201.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid201

theorem valid202 : table202.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid202

theorem valid203 : table203.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid203


end Erdos151.Cap21.Nested.Duo
