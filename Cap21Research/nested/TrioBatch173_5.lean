import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid20 : table20.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid20

theorem valid21 : table21.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid21

theorem valid22 : table22.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid22

theorem valid23 : table23.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid23


end Erdos151.Cap21.Nested.Trio
