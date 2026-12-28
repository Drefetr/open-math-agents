import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid12 : table12.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid12

theorem valid13 : table13.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid13

theorem valid14 : table14.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid14

theorem valid15 : table15.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid15


end Erdos151.Cap21.Nested.Trio
