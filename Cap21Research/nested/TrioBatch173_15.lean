import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid60 : table60.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid60

theorem valid61 : table61.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid61

theorem valid62 : table62.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid62

theorem valid63 : table63.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid63


end Erdos151.Cap21.Nested.Trio
