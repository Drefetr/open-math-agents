import TrioTables173
import Inputs179
import NestedColbound30

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use30 : Permit := fun j =>
  if h : j = 30 then Packed.bound30.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid114 : table114.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid114

theorem valid115 : table115.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid115

theorem valid116 : table116.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid116

theorem valid117 : table117.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid117

theorem valid118 : table118.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid118

theorem valid119 : table119.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid119

theorem valid120 : table120.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid120

theorem valid121 : table121.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid121


end Erdos151.Cap21.Nested.Trio
