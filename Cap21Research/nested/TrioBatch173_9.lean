import TrioTables173
import Inputs179

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid36 : table36.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid36

theorem valid37 : table37.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid37

theorem valid38 : table38.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid38

theorem valid39 : table39.Valid inputs simple := by
  constructor <;> decide +kernel
#print axioms valid39


end Erdos151.Cap21.Nested.Trio
