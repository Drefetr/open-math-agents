import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid140 : table140.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid140

theorem valid141 : table141.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid141

theorem valid142 : table142.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid142

theorem valid143 : table143.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid143


end Erdos151.Cap21.Nested.Duo
