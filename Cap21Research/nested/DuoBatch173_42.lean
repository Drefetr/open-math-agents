import DuoTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid168 : table168.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid168

theorem valid169 : table169.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid169

theorem valid170 : table170.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid170

theorem valid171 : table171.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid171


end Erdos151.Cap21.Nested.Duo
