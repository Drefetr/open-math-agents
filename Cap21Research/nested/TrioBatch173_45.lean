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

theorem valid249 : table249.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid249

theorem valid250 : table250.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid250

theorem valid251 : table251.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid251

theorem valid252 : table252.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid252

theorem valid253 : table253.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid253

theorem valid254 : table254.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid254

theorem valid255 : table255.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid255

theorem valid256 : table256.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid256


end Erdos151.Cap21.Nested.Trio
