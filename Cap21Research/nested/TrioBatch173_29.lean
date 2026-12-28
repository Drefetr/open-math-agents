import TrioTables173
import Inputs179
import NestedColbound31

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use31 : Permit := fun j =>
  if h : j = 31 then Packed.bound31.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid124 : table124.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid124

theorem valid125 : table125.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid125

theorem valid126 : table126.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid126

theorem valid127 : table127.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid127

theorem valid128 : table128.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid128

theorem valid129 : table129.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid129

theorem valid130 : table130.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid130

theorem valid131 : table131.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid131


end Erdos151.Cap21.Nested.Trio
