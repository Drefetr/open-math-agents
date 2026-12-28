import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid28 : table28.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid28

theorem valid29 : table29.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid29

theorem valid30 : table30.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid30

theorem valid31 : table31.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid31


end Erdos151.Cap21.Nested.Trio
