import Tables176
import Inputs179

namespace Erdos151.Cap21.Reach
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid51 : table51.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid51

theorem valid52 : table52.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid52

theorem valid53 : table53.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid53


end Erdos151.Cap21.Reach
