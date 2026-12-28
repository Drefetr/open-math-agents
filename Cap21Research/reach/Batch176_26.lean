import Tables176
import Inputs179

namespace Erdos151.Cap21.Reach
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid78 : table78.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid78

theorem valid79 : table79.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid79

theorem valid80 : table80.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid80


end Erdos151.Cap21.Reach
