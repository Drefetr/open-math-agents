import Tables178
import Inputs179

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid44 : table44.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid44

theorem valid45 : table45.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid45

theorem valid46 : table46.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid46

theorem valid47 : table47.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid47


end Erdos151.Cap21.Paired
