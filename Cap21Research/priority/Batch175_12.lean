import Tables175
import Inputs179

namespace Erdos151.Cap21.Priority
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid36 : table36.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid36

theorem valid37 : table37.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid37

theorem valid38 : table38.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid38


end Erdos151.Cap21.Priority
