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

theorem valid209 : table209.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid209

theorem valid210 : table210.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid210

theorem valid211 : table211.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid211

theorem valid212 : table212.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid212

theorem valid213 : table213.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid213

theorem valid214 : table214.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid214

theorem valid215 : table215.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid215

theorem valid216 : table216.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid216


end Erdos151.Cap21.Nested.Trio
