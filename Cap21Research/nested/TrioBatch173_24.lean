import TrioTables173
import Inputs179
import NestedColbound27

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use27 : Permit := fun j =>
  if h : j = 27 then Packed.bound27.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid99 : table99.Valid inputs use27 := by
  constructor <;> decide +kernel
#print axioms valid99

theorem valid100 : table100.Valid inputs use27 := by
  constructor <;> decide +kernel
#print axioms valid100

theorem valid101 : table101.Valid inputs use27 := by
  constructor <;> decide +kernel
#print axioms valid101

theorem valid102 : table102.Valid inputs use27 := by
  constructor <;> decide +kernel
#print axioms valid102

theorem valid103 : table103.Valid inputs use27 := by
  constructor <;> decide +kernel
#print axioms valid103


end Erdos151.Cap21.Nested.Trio
