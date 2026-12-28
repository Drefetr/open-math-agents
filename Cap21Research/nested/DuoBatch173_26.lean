import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid104 : table104.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid104

theorem valid105 : table105.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid105

theorem valid106 : table106.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid106

theorem valid107 : table107.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid107


end Erdos151.Cap21.Nested.Duo
