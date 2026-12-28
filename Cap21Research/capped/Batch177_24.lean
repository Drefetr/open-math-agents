import Tables177
import Inputs179

namespace Erdos151.Cap21.Capped
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid96 : table96.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid96

theorem valid97 : table97.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid97

theorem valid98 : table98.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid98

theorem valid99 : table99.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid99


end Erdos151.Cap21.Capped
