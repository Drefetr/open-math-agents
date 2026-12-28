import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid64 : table64.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid64

theorem valid65 : table65.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid65

theorem valid66 : table66.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid66

theorem valid67 : table67.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid67


end Erdos151.Cap21.Nested.Trio
