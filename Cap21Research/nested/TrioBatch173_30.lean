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

theorem valid132 : table132.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid132

theorem valid133 : table133.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid133

theorem valid134 : table134.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid134

theorem valid135 : table135.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid135

theorem valid136 : table136.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid136

theorem valid137 : table137.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid137

theorem valid138 : table138.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid138

theorem valid139 : table139.Valid inputs use31 := by
  constructor <;> decide +kernel
#print axioms valid139


end Erdos151.Cap21.Nested.Trio
