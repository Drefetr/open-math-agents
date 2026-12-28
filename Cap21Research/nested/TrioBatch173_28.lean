import TrioTables173
import Inputs179
import NestedColbound30

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use30 : Permit := fun j =>
  if h : j = 30 then Packed.bound30.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid122 : table122.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid122

theorem valid123 : table123.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid123


end Erdos151.Cap21.Nested.Trio
