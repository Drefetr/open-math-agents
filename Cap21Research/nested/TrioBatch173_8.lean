import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid32 : table32.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid32

theorem valid33 : table33.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid33

theorem valid34 : table34.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid34

theorem valid35 : table35.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid35


end Erdos151.Cap21.Nested.Trio
