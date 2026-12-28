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

theorem valid196 : table196.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid196

theorem valid197 : table197.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid197

theorem valid198 : table198.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid198

theorem valid199 : table199.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid199

theorem valid200 : table200.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid200


end Erdos151.Cap21.Nested.Trio
