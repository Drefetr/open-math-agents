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

theorem valid172 : table172.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid172

theorem valid173 : table173.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid173

theorem valid174 : table174.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid174

theorem valid175 : table175.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid175

theorem valid176 : table176.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid176

theorem valid177 : table177.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid177

theorem valid178 : table178.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid178

theorem valid179 : table179.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid179


end Erdos151.Cap21.Nested.Trio
