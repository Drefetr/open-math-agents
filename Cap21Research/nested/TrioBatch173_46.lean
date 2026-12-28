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

theorem valid257 : table257.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid257

theorem valid258 : table258.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid258

theorem valid259 : table259.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid259

theorem valid260 : table260.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid260


end Erdos151.Cap21.Nested.Trio
