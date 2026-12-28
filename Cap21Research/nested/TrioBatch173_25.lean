import TrioTables173
import Inputs179
import NestedColbound28

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use28 : Permit := fun j =>
  if h : j = 28 then Packed.bound28.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid104 : table104.Valid inputs use28 := by
  constructor <;> decide +kernel
#print axioms valid104

theorem valid105 : table105.Valid inputs use28 := by
  constructor <;> decide +kernel
#print axioms valid105


end Erdos151.Cap21.Nested.Trio
