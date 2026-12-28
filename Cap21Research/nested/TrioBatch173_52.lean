import TrioTables173
import Inputs179
import NestedColbound35

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use35 : Permit := fun j =>
  if h : j = 35 then Packed.bound35.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid297 : table297.Valid inputs use35 := by
  constructor <;> decide +kernel
#print axioms valid297

theorem valid298 : table298.Valid inputs use35 := by
  constructor <;> decide +kernel
#print axioms valid298

theorem valid299 : table299.Valid inputs use35 := by
  constructor <;> decide +kernel
#print axioms valid299

theorem valid300 : table300.Valid inputs use35 := by
  constructor <;> decide +kernel
#print axioms valid300

theorem valid301 : table301.Valid inputs use35 := by
  constructor <;> decide +kernel
#print axioms valid301

theorem valid302 : table302.Valid inputs use35 := by
  constructor <;> decide +kernel
#print axioms valid302


end Erdos151.Cap21.Nested.Trio
