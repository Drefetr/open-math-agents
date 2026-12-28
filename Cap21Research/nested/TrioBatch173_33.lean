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

theorem valid156 : table156.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid156

theorem valid157 : table157.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid157

theorem valid158 : table158.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid158

theorem valid159 : table159.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid159

theorem valid160 : table160.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid160

theorem valid161 : table161.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid161

theorem valid162 : table162.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid162

theorem valid163 : table163.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid163


end Erdos151.Cap21.Nested.Trio
