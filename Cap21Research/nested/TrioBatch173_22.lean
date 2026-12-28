import TrioTables173
import Inputs179
import NestedColbound25

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use25 : Permit := fun j =>
  if h : j = 25 then Packed.bound25.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid86 : table86.Valid inputs use25 := by
  constructor <;> decide +kernel
#print axioms valid86

theorem valid87 : table87.Valid inputs use25 := by
  constructor <;> decide +kernel
#print axioms valid87

theorem valid88 : table88.Valid inputs use25 := by
  constructor <;> decide +kernel
#print axioms valid88

theorem valid89 : table89.Valid inputs use25 := by
  constructor <;> decide +kernel
#print axioms valid89

theorem valid90 : table90.Valid inputs use25 := by
  constructor <;> decide +kernel
#print axioms valid90

theorem valid91 : table91.Valid inputs use25 := by
  constructor <;> decide +kernel
#print axioms valid91

theorem valid92 : table92.Valid inputs use25 := by
  constructor <;> decide +kernel
#print axioms valid92


end Erdos151.Cap21.Nested.Trio
