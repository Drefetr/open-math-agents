import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid40 : table40.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid40

theorem valid41 : table41.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid41

theorem valid42 : table42.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid42

theorem valid43 : table43.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid43


end Erdos151.Cap21.Nested.Trio
