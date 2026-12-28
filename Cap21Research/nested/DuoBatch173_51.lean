import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid204 : table204.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid204

theorem valid205 : table205.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid205

theorem valid206 : table206.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid206

theorem valid207 : table207.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid207


end Erdos151.Cap21.Nested.Duo
