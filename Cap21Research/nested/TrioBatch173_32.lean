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

theorem valid148 : table148.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid148

theorem valid149 : table149.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid149

theorem valid150 : table150.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid150

theorem valid151 : table151.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid151

theorem valid152 : table152.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid152

theorem valid153 : table153.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid153

theorem valid154 : table154.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid154

theorem valid155 : table155.Valid inputs use32 := by
  constructor <;> decide +kernel
#print axioms valid155


end Erdos151.Cap21.Nested.Trio
