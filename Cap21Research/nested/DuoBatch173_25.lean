import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid100 : table100.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid100

theorem valid101 : table101.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid101

theorem valid102 : table102.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid102

theorem valid103 : table103.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid103


end Erdos151.Cap21.Nested.Duo
