import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid84 : table84.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid84

theorem valid85 : table85.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid85


end Erdos151.Cap21.Nested.Trio
