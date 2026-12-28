import TrioTables173
import Inputs179
import NestedColbound31

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use31 : Permit := fun j =>
  if h : j = 31 then Packed.bound31.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid140 : table140.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid140

theorem valid141 : table141.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid141

theorem valid142 : table142.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid142

theorem valid143 : table143.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid143

theorem valid144 : table144.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid144

theorem valid145 : table145.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid145

theorem valid146 : table146.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid146

theorem valid147 : table147.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid147


end Erdos151.Cap21.Nested.Trio
