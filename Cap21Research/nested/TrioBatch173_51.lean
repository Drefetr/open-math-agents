import TrioTables173
import Inputs179
import NestedColbound34

namespace Erdos151.Cap21.Nested.Trio
open Erdos151.Cap21.Replay
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def use34 : Permit := fun j =>
  if h : j = 34 then Packed.bound34.cast (by intro i; rw [h])
  else ⟨0,0,false,by simp⟩

theorem valid293 : table293.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid293

theorem valid294 : table294.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid294

theorem valid295 : table295.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid295

theorem valid296 : table296.Valid inputs use34 := by
  constructor <;> decide +kernel
#print axioms valid296


end Erdos151.Cap21.Nested.Trio
