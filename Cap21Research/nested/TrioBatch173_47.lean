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

theorem valid261 : table261.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid261

theorem valid262 : table262.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid262

theorem valid263 : table263.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid263

theorem valid264 : table264.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid264

theorem valid265 : table265.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid265

theorem valid266 : table266.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid266

theorem valid267 : table267.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid267

theorem valid268 : table268.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid268


end Erdos151.Cap21.Nested.Trio
