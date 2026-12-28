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

theorem valid225 : table225.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid225

theorem valid226 : table226.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid226

theorem valid227 : table227.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid227

theorem valid228 : table228.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid228

theorem valid229 : table229.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid229

theorem valid230 : table230.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid230

theorem valid231 : table231.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid231

theorem valid232 : table232.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid232


end Erdos151.Cap21.Nested.Trio
