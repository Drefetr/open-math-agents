import TrioTables173
import Inputs179
import NestedColbound34

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use34 : Permit := fun j =>
  if h : j = 34 then Packed.bound34.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid269 : table269.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid269

theorem valid270 : table270.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid270

theorem valid271 : table271.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid271

theorem valid272 : table272.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid272

theorem valid273 : table273.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid273

theorem valid274 : table274.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid274

theorem valid275 : table275.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid275

theorem valid276 : table276.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid276


end Erdos151.Cap21.Nested.Trio
