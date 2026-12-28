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

theorem valid106 : table106.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid106

theorem valid107 : table107.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid107

theorem valid108 : table108.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid108

theorem valid109 : table109.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid109

theorem valid110 : table110.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid110

theorem valid111 : table111.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid111

theorem valid112 : table112.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid112

theorem valid113 : table113.Valid inputs use30 := by
  constructor <;> decide +kernel
#print axioms valid113


end Erdos151.Cap21.Nested.Trio
