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

theorem valid233 : table233.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid233

theorem valid234 : table234.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid234

theorem valid235 : table235.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid235

theorem valid236 : table236.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid236

theorem valid237 : table237.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid237

theorem valid238 : table238.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid238

theorem valid239 : table239.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid239

theorem valid240 : table240.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid240


end Erdos151.Cap21.Nested.Trio
