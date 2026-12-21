import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_10_16 : List Tree := [(.fork 4 3 (.fork 1 3 (.fork 7 3 (.fork 6 3 (.fork 4 2 (.fork 1 2 (.fork 0 3 (.fork 7 1 (.raw 2) (.fork 6 2 (.raw 2) (.raw 5))) (.fork 7 1 (.fork 6 1 .paid (.raw 4)) (.fork 6 1 (.raw 4) (.fork 4 1 (.raw 4) (.fork 7 2 (.raw 4) (.net 4)))))) (.fork 0 3 (.fork 7 1 (.fork 6 1 (.raw 2) (.raw 5)) (.raw 5)) (.net 4))) (.fork 0 3 (.fork 6 1 (.fork 7 1 .paid (.raw 8)) (.fork 7 1 (.raw 5) (.fork 1 2 (.raw 8) (.fork 7 2 (.raw 5) (.net 8))))) (.net 4))) (.fork 7 1 (.net 10) (.fork 4 2 (.fork 1 2 (.fork 0 3 (.raw 10) (.fork 1 1 (.fork 4 1 .paid .paid) .paid)) (.net 10)) (.net 10)))) (.fork 6 1 (.net 11) (.fork 4 2 (.fork 1 2 (.fork 4 1 (.fork 1 1 (.net 11) (.net 11)) (.net 11)) (.net 11)) (.net 11)))) (.fork 6 1 (.net 5) (.fork 7 1 (.net 5) (.fork 4 2 (.net 5) (.net 5))))) (.fork 7 1 (.net 8) (.fork 6 1 (.net 8) (.fork 1 2 (.net 8) (.net 8)))))]
theorem chunk0_10_16_ok : Covered (grp batch0 10) [211] :=
  run_ok (grp batch0 10) [211] chunk0_10_16 (by decide +kernel)

private def chunk0_10_17 : List Tree := [(.fork 2 3 (.fork 4 3 (.fork 1 3 (.fork 7 3 (.fork 6 3 (.fork 4 2 (.fork 1 2 (.fork 2 2 (.fork 7 2 (.fork 6 2 (.fork 0 3 (.fork 4 1 (.raw 2) (.fork 6 1 (.raw 2) (.fork 7 1 (.raw 2) (.raw 5)))) (.fork 2 1 (.raw 4) (.fork 4 1 (.raw 4) (.net 4)))) (.fork 4 1 (.fork 0 1 (.raw 2) (.raw 4)) (.net 6))) (.fork 6 2 (.fork 1 1 (.fork 0 1 (.raw 2) (.raw 4)) (.net 6)) (.net 10))) (.fork 0 1 (.net 2) (.fork 0 3 (.fork 7 2 (.raw 6) (.net 6)) (.net 4)))) (.fork 2 2 (.fork 7 2 (.fork 0 3 (.fork 7 1 (.fork 0 1 (.net 2) (.raw 10)) (.net 5)) (.net 4)) (.net 5)) (.net 4))) (.fork 2 2 (.fork 6 2 (.fork 0 3 (.fork 1 2 (.fork 6 1 (.fork 0 1 (.net 2) (.raw 11)) (.net 6)) (.net 5)) (.net 4)) (.net 5)) (.net 4))) (.fork 0 1 (.net 10) (.fork 2 1 (.net 10) (.fork 1 1 (.net 10) (.net 10))))) (.fork 0 1 (.net 11) (.fork 2 1 (.net 11) (.fork 4 1 (.net 11) (.net 11))))) (.fork 0 1 (.net 5) (.fork 2 2 (.fork 7 2 (.fork 4 2 (.fork 2 1 (.net 5) (.net 5)) (.net 5)) .paid) .paid))) (.fork 0 1 (.net 8) (.fork 2 2 (.fork 6 2 (.fork 1 2 (.fork 2 1 (.net 8) (.net 8)) (.net 8)) .paid) .paid))) (.fork 4 1 (.net 6) (.net 6)))]
theorem chunk0_10_17_ok : Covered (grp batch0 10) [215] :=
  run_ok (grp batch0 10) [215] chunk0_10_17 (by decide +kernel)

private def chunk0_10_18 : List Tree := [(.fork 4 3 (.fork 3 3 (.fork 6 3 (.fork 1 3 (.fork 6 2 (.fork 1 2 (.fork 4 2 (.fork 3 2 (.fork 7 3 (.fork 0 3 (.fork 7 1 (.fork 4 1 (.raw 2) (.fork 0 1 (.net 2) (.fork 6 1 (.raw 2) (.raw 5)))) (.fork 0 2 (.fork 3 1 (.raw 2) (.fork 1 1 (.raw 2) (.raw 5))) (.raw 7))) (.fork 3 1 (.raw 4) (.fork 1 1 (.raw 4) (.net 4)))) (.fork 0 3 (.fork 4 1 (.raw 11) (.fork 6 1 (.raw 11) (.net 11))) (.fork 4 1 (.fork 1 1 (.fork 3 1 .paid .paid) .paid) .paid))) (.fork 0 1 (.net 2) (.fork 7 1 (.net 5) (.fork 7 3 (.fork 0 3 (.raw 7) (.net 4)) (.net 11))))) (.fork 7 1 (.net 2) (.fork 0 1 (.net 5) (.fork 3 2 (.fork 7 3 (.fork 0 3 (.raw 8) (.net 4)) (.net 11)) (.net 7))))) (.fork 3 2 (.fork 7 3 (.fork 0 3 (.fork 4 2 (.fork 7 1 (.fork 0 1 .paid (.raw 5)) (.fork 0 1 (.raw 5) (.fork 3 1 (.raw 5) (.fork 4 1 (.raw 5) (.net 5))))) (.net 5)) (.net 4)) (.net 11)) (.net 5))) (.fork 4 2 (.fork 7 3 (.fork 0 3 (.fork 3 2 (.fork 1 2 (.fork 7 1 (.fork 0 1 .paid (.raw 7)) (.fork 0 1 (.raw 8) (.fork 4 1 (.raw 7) (.fork 3 1 (.raw 8) (.net 5))))) (.net 5)) (.net 7)) (.net 4)) (.net 11)) (.net 5))) (.fork 7 1 (.net 5) (.fork 0 1 (.net 5) (.fork 4 1 (.net 5) (.fork 3 1 (.net 5) (.net 5)))))) (.fork 7 1 (.net 10) (.fork 0 1 (.net 10) (.fork 3 1 (.net 10) (.fork 4 1 (.net 10) (.net 10)))))) (.fork 6 2 (.net 7) .paid)) (.fork 1 2 (.net 8) .paid))]
theorem chunk0_10_18_ok : Covered (grp batch0 10) [219] :=
  run_ok (grp batch0 10) [219] chunk0_10_18 (by decide +kernel)


end Erdos151.Order67.Master.Price125
