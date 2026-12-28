import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid160 : table160.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid160

theorem valid161 : table161.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid161

theorem valid162 : table162.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid162

theorem valid163 : table163.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid163


end Erdos151.Cap21.Nested.Duo
