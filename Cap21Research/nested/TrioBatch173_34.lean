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

theorem valid164 : table164.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid164

theorem valid165 : table165.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid165

theorem valid166 : table166.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid166

theorem valid167 : table167.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid167

theorem valid168 : table168.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid168

theorem valid169 : table169.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid169

theorem valid170 : table170.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid170

theorem valid171 : table171.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid171


end Erdos151.Cap21.Nested.Trio
