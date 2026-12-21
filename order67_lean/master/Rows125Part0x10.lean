import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_10_5 : List Tree := [(.fork 3 3 (.fork 0 3 (.fork 6 3 (.fork 2 3 (.fork 6 2 (.fork 2 2 (.fork 3 2 (.fork 0 2 (.fork 5 3 (.fork 4 3 (.fork 5 1 (.fork 0 1 (.raw 2) (.fork 4 1 (.net 2) (.fork 6 1 (.raw 2) (.raw 4)))) (.fork 4 2 (.fork 3 1 (.raw 2) (.fork 2 1 (.raw 2) (.raw 4))) (.raw 4))) (.fork 3 1 (.raw 8) (.fork 2 1 (.raw 8) (.net 8)))) (.fork 4 3 (.fork 0 1 (.raw 9) (.fork 6 1 (.raw 9) (.net 9))) (.fork 3 1 (.fork 0 1 .paid .paid) .paid))) (.fork 5 1 (.net 2) (.fork 4 1 (.net 4) (.fork 5 3 (.fork 4 3 (.raw 4) (.net 8)) (.net 9))))) (.fork 4 1 (.net 2) (.fork 5 1 (.net 4) (.fork 0 2 (.fork 5 3 (.fork 4 3 (.raw 7) (.net 8)) (.net 9)) (.net 4))))) (.fork 3 2 (.fork 5 3 (.fork 4 3 (.fork 0 2 (.fork 5 1 (.fork 4 1 .paid (.raw 6)) (.fork 4 1 (.raw 4) (.fork 3 1 (.raw 4) (.fork 0 1 (.raw 6) (.net 4))))) (.net 4)) (.net 8)) (.net 9)) (.net 6))) (.fork 0 2 (.fork 5 3 (.fork 4 3 (.fork 3 2 (.fork 2 2 (.fork 5 1 (.fork 4 1 .paid (.raw 7)) (.fork 4 1 (.raw 4) (.fork 0 1 (.raw 7) (.fork 3 1 (.raw 4) (.net 4))))) (.net 6)) (.net 7)) (.net 8)) (.net 9)) (.net 4))) (.fork 5 1 (.net 6) (.fork 4 1 (.net 6) (.fork 0 1 (.net 6) (.fork 3 1 (.net 6) (.net 6)))))) (.fork 5 1 (.net 10) (.fork 4 1 (.net 10) (.fork 3 1 (.net 10) (.fork 0 1 (.net 10) (.net 10)))))) (.fork 2 2 (.net 4) .paid)) (.fork 6 2 (.net 7) .paid))]
theorem chunk0_10_5_ok : Covered (grp batch0 10) [125] :=
  run_ok (grp batch0 10) [125] chunk0_10_5 (by decide +kernel)

private def chunk0_10_6 : List Tree := [(.fork 6 3 (.fork 1 3 (.fork 4 3 (.fork 3 3 (.fork 4 2 (.fork 3 2 (.fork 6 2 (.fork 1 2 (.fork 5 3 (.fork 2 3 (.fork 5 1 (.fork 1 1 (.raw 2) (.fork 2 1 (.net 2) (.fork 3 1 (.raw 2) (.raw 5)))) (.fork 2 2 (.fork 6 1 (.raw 2) (.fork 4 1 (.raw 2) (.raw 5))) (.raw 5))) (.fork 6 1 (.raw 6) (.fork 4 1 (.raw 6) (.net 6)))) (.fork 2 3 (.fork 1 1 (.raw 9) (.fork 3 1 (.raw 9) (.net 9))) (.fork 6 1 (.fork 1 1 .paid .paid) .paid))) (.fork 5 1 (.net 2) (.fork 2 1 (.net 5) (.fork 5 3 (.fork 2 3 (.raw 5) (.net 6)) (.net 9))))) (.fork 2 1 (.net 2) (.fork 5 1 (.net 5) (.fork 1 2 (.fork 5 3 (.fork 2 3 (.raw 10) (.net 6)) (.net 9)) (.net 5))))) (.fork 1 2 (.fork 5 3 (.fork 2 3 (.fork 6 2 (.fork 5 1 (.fork 2 1 .paid (.raw 7)) (.fork 2 1 (.raw 5) (.fork 1 1 (.raw 7) (.fork 6 1 (.raw 5) (.net 5))))) (.net 7)) (.net 6)) (.net 9)) (.net 5))) (.fork 6 2 (.fork 5 3 (.fork 2 3 (.fork 1 2 (.fork 3 2 (.fork 5 1 (.fork 2 1 .paid (.raw 8)) (.fork 2 1 (.raw 5) (.fork 6 1 (.raw 5) (.fork 1 1 (.raw 8) (.net 5))))) (.net 7)) (.net 5)) (.net 6)) (.net 9)) (.net 7))) (.fork 5 1 (.net 7) (.fork 2 1 (.net 7) (.fork 6 1 (.net 7) (.fork 1 1 (.net 7) (.net 7)))))) (.fork 5 1 (.net 8) (.fork 2 1 (.net 8) (.fork 1 1 (.net 8) (.fork 6 1 (.net 8) (.net 8)))))) (.fork 4 2 (.net 5) .paid)) (.fork 3 2 (.net 10) .paid))]
theorem chunk0_10_6_ok : Covered (grp batch0 10) [126] :=
  run_ok (grp batch0 10) [126] chunk0_10_6 (by decide +kernel)


end Erdos151.Order67.Master.Price125
