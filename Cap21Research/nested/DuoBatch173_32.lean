import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid128 : table128.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid128

theorem valid129 : table129.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid129

theorem valid130 : table130.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid130

theorem valid131 : table131.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid131


end Erdos151.Cap21.Nested.Duo
