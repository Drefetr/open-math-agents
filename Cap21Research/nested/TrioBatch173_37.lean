import TrioTables173
import Inputs179
import NestedColbound32

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use32 : Permit := fun j =>
  if h : j = 32 then Packed.bound32.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid188 : table188.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid188

theorem valid189 : table189.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid189

theorem valid190 : table190.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid190

theorem valid191 : table191.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid191

theorem valid192 : table192.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid192

theorem valid193 : table193.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid193

theorem valid194 : table194.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid194

theorem valid195 : table195.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid195


end Erdos151.Cap21.Nested.Trio
