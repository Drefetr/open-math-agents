import TrioTables173
import Inputs179
import NestedColbound26

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use26 : Permit := fun j =>
  if h : j = 26 then Packed.bound26.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid93 : table93.Valid inputs use26 := by
  constructor <;> decide +kernel
#print axioms valid93

theorem valid94 : table94.Valid inputs use26 := by
  constructor <;> decide +kernel
#print axioms valid94

theorem valid95 : table95.Valid inputs use26 := by
  constructor <;> decide +kernel
#print axioms valid95

theorem valid96 : table96.Valid inputs use26 := by
  constructor <;> decide +kernel
#print axioms valid96

theorem valid97 : table97.Valid inputs use26 := by
  constructor <;> decide +kernel
#print axioms valid97

theorem valid98 : table98.Valid inputs use26 := by
  constructor <;> decide +kernel
#print axioms valid98


end Erdos151.Cap21.Nested.Trio
