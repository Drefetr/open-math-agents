import TrioTables173
import Inputs179
import NestedColbound33

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use33 : Permit := fun j =>
  if h : j = 33 then Packed.bound33.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid217 : table217.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid217

theorem valid218 : table218.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid218

theorem valid219 : table219.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid219

theorem valid220 : table220.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid220

theorem valid221 : table221.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid221

theorem valid222 : table222.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid222

theorem valid223 : table223.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid223

theorem valid224 : table224.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid224


end Erdos151.Cap21.Nested.Trio
