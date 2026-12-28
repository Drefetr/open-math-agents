import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid52 : table52.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid52

theorem valid53 : table53.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid53

theorem valid54 : table54.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid54

theorem valid55 : table55.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid55


end Erdos151.Cap21.Nested.Trio
