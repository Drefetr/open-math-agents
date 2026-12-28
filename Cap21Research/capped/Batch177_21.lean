import Tables177
import Inputs179

namespace Erdos151.Cap21.Capped
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid84 : table84.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid84

theorem valid85 : table85.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid85

theorem valid86 : table86.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid86

theorem valid87 : table87.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid87


end Erdos151.Cap21.Capped
