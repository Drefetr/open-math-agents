import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid0 : table0.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid0

theorem valid1 : table1.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid1

theorem valid2 : table2.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid2

theorem valid3 : table3.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid3


end Erdos151.Cap21.Nested.Trio
