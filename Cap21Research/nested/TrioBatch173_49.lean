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

theorem valid277 : table277.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid277

theorem valid278 : table278.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid278

theorem valid279 : table279.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid279

theorem valid280 : table280.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid280

theorem valid281 : table281.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid281

theorem valid282 : table282.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid282

theorem valid283 : table283.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid283

theorem valid284 : table284.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid284


end Erdos151.Cap21.Nested.Trio
