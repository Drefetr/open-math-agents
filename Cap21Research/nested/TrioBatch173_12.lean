import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid48 : table48.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid48

theorem valid49 : table49.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid49

theorem valid50 : table50.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid50

theorem valid51 : table51.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid51


end Erdos151.Cap21.Nested.Trio
