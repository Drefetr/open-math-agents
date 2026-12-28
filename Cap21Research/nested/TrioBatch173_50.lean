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

theorem valid285 : table285.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid285

theorem valid286 : table286.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid286

theorem valid287 : table287.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid287

theorem valid288 : table288.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid288

theorem valid289 : table289.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid289

theorem valid290 : table290.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid290

theorem valid291 : table291.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid291

theorem valid292 : table292.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid292


end Erdos151.Cap21.Nested.Trio
