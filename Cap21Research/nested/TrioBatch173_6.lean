import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid24 : table24.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid24

theorem valid25 : table25.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid25

theorem valid26 : table26.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid26

theorem valid27 : table27.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid27


end Erdos151.Cap21.Nested.Trio
