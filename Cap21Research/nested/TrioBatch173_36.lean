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

theorem valid180 : table180.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid180

theorem valid181 : table181.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid181

theorem valid182 : table182.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid182

theorem valid183 : table183.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid183

theorem valid184 : table184.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid184

theorem valid185 : table185.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid185

theorem valid186 : table186.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid186

theorem valid187 : table187.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid187


end Erdos151.Cap21.Nested.Trio
