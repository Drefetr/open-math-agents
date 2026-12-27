import Tables178
import Inputs179

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem valid4 : table4.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid4

theorem valid5 : table5.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid5

theorem valid6 : table6.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid6

theorem valid7 : table7.Valid inputs := by
  constructor <;> decide +kernel
#print axioms valid7


end Erdos151.Cap21.Paired
