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

theorem valid201 : table201.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid201

theorem valid202 : table202.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid202

theorem valid203 : table203.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid203

theorem valid204 : table204.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid204

theorem valid205 : table205.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid205

theorem valid206 : table206.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid206

theorem valid207 : table207.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid207

theorem valid208 : table208.Valid inputs use33 := by
  constructor <;> decide +kernel
#print axioms valid208


end Erdos151.Cap21.Nested.Trio
