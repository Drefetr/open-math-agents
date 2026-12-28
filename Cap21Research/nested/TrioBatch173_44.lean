import TrioTables173
import Inputs179
import NestedColbound33

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use33 : Permit := fun j =>
  if h : j = 33 then Packed.bound33.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid241 : table241.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid241

theorem valid242 : table242.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid242

theorem valid243 : table243.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid243

theorem valid244 : table244.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid244

theorem valid245 : table245.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid245

theorem valid246 : table246.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid246

theorem valid247 : table247.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid247

theorem valid248 : table248.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid248


end Erdos151.Cap21.Nested.Trio
