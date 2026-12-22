import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_10_10 : List Tree := [(.fork 7 3 (.fork 5 3 (.fork 2 3 (.fork 1 3 (.fork 7 2 (.fork 5 2 (.fork 3 3 (.fork 2 1 (.raw 2) (.fork 1 2 (.raw 2) (.raw 5))) (.fork 2 1 (.fork 1 1 .paid (.raw 7)) (.fork 1 1 (.raw 7) (.fork 7 1 (.raw 7) (.fork 2 2 (.raw 7) (.net 7)))))) (.fork 3 3 (.fork 2 1 (.fork 1 1 (.raw 2) (.raw 5)) (.raw 9)) (.net 7))) (.fork 3 3 (.fork 1 1 (.fork 2 1 .paid (.raw 11)) (.fork 2 1 (.raw 9) (.fork 5 2 (.raw 11) (.fork 2 2 (.raw 9) (.net 11))))) (.net 7))) (.fork 2 1 (.net 5) (.fork 7 2 (.fork 5 2 (.fork 3 3 (.raw 5) (.fork 5 1 (.fork 2 2 (.fork 7 1 .paid .paid) .paid) .paid)) (.net 5)) (.net 5)))) (.fork 1 1 (.net 6) (.fork 7 2 (.fork 5 2 (.fork 7 1 (.fork 5 1 (.net 6) (.net 6)) (.net 6)) (.net 6)) (.net 6)))) (.fork 1 1 (.net 9) (.fork 2 1 (.net 9) (.fork 7 2 (.net 9) (.net 9))))) (.fork 2 1 (.net 11) (.fork 1 1 (.net 11) (.fork 5 2 (.net 11) (.net 11)))))]
theorem chunk0_10_10_ok : Covered (grp batch0 10) [174] :=
  run_ok (grp batch0 10) [174] chunk0_10_10 (by decide +kernel)

private def chunk0_10_11 : List Tree := [(.fork 5 3 (.fork 0 3 (.fork 7 3 (.fork 2 3 (.fork 7 2 (.fork 2 2 (.fork 5 2 (.fork 0 2 (.fork 3 3 (.fork 1 3 (.fork 3 1 (.fork 0 1 (.raw 2) (.fork 1 1 (.net 2) (.fork 7 1 (.raw 2) (.raw 4)))) (.fork 1 2 (.fork 5 1 (.raw 2) (.fork 2 1 (.raw 2) (.raw 4))) (.raw 4))) (.fork 5 1 (.raw 5) (.fork 2 1 (.raw 5) (.net 5)))) (.fork 1 3 (.fork 0 1 (.raw 7) (.fork 7 1 (.raw 7) (.net 7))) (.fork 5 1 (.fork 0 1 .paid .paid) .paid))) (.fork 3 1 (.net 2) (.fork 1 1 (.net 4) (.fork 3 3 (.fork 1 3 (.raw 4) (.net 5)) (.net 7))))) (.fork 1 1 (.net 2) (.fork 3 1 (.net 4) (.fork 0 2 (.fork 3 3 (.fork 1 3 (.raw 9) (.net 5)) (.net 7)) (.net 4))))) (.fork 5 2 (.fork 3 3 (.fork 1 3 (.fork 0 2 (.fork 3 1 (.fork 1 1 .paid (.raw 6)) (.fork 1 1 (.raw 4) (.fork 5 1 (.raw 4) (.fork 0 1 (.raw 6) (.net 4))))) (.net 4)) (.net 5)) (.net 7)) (.net 6))) (.fork 0 2 (.fork 3 3 (.fork 1 3 (.fork 5 2 (.fork 2 2 (.fork 3 1 (.fork 1 1 .paid (.raw 9)) (.fork 1 1 (.raw 4) (.fork 0 1 (.raw 9) (.fork 5 1 (.raw 4) (.net 4))))) (.net 6)) (.net 9)) (.net 5)) (.net 7)) (.net 4))) (.fork 3 1 (.net 6) (.fork 1 1 (.net 6) (.fork 0 1 (.net 6) (.fork 5 1 (.net 6) (.net 6)))))) (.fork 3 1 (.net 11) (.fork 1 1 (.net 11) (.fork 5 1 (.net 11) (.fork 0 1 (.net 11) (.net 11)))))) (.fork 2 2 (.net 4) .paid)) (.fork 7 2 (.net 9) .paid))]
theorem chunk0_10_11_ok : Covered (grp batch0 10) [175] :=
  run_ok (grp batch0 10) [175] chunk0_10_11 (by decide +kernel)

private def chunk0_10_12 : List Tree := [(.fork 7 3 (.fork 4 3 (.fork 5 3 (.fork 1 3 (.fork 5 2 (.fork 1 2 (.fork 7 2 (.fork 4 2 (.fork 3 3 (.fork 2 3 (.fork 3 1 (.fork 4 1 (.raw 2) (.fork 2 1 (.net 2) (.fork 5 1 (.raw 2) (.raw 5)))) (.fork 2 2 (.fork 7 1 (.raw 2) (.fork 1 1 (.raw 2) (.raw 5))) (.raw 8))) (.fork 7 1 (.raw 6) (.fork 1 1 (.raw 6) (.net 6)))) (.fork 2 3 (.fork 4 1 (.raw 7) (.fork 5 1 (.raw 7) (.net 7))) (.fork 7 1 (.fork 1 1 (.fork 4 1 .paid .paid) .paid) .paid))) (.fork 3 1 (.net 2) (.fork 2 1 (.net 5) (.fork 3 3 (.fork 2 3 (.raw 8) (.net 6)) (.net 7))))) (.fork 2 1 (.net 2) (.fork 3 1 (.net 5) (.fork 4 2 (.fork 3 3 (.fork 2 3 (.raw 11) (.net 6)) (.net 7)) (.net 8))))) (.fork 7 2 (.fork 3 3 (.fork 2 3 (.fork 4 2 (.fork 3 1 (.fork 2 1 .paid (.raw 5)) (.fork 2 1 (.raw 5) (.fork 7 1 (.raw 5) (.fork 4 1 (.raw 5) (.net 5))))) (.net 5)) (.net 6)) (.net 7)) (.net 5))) (.fork 4 2 (.fork 3 3 (.fork 2 3 (.fork 7 2 (.fork 1 2 (.fork 3 1 (.fork 2 1 .paid (.raw 9)) (.fork 2 1 (.raw 8) (.fork 4 1 (.raw 9) (.fork 7 1 (.raw 8) (.net 5))))) (.net 5)) (.net 9)) (.net 6)) (.net 7)) (.net 5))) (.fork 3 1 (.net 5) (.fork 2 1 (.net 5) (.fork 4 1 (.net 5) (.fork 7 1 (.net 5) (.net 5)))))) (.fork 3 1 (.net 9) (.fork 2 1 (.net 9) (.fork 7 1 (.net 9) (.fork 4 1 (.net 9) (.net 9)))))) (.fork 1 2 (.net 8) .paid)) (.fork 5 2 (.net 11) .paid))]
theorem chunk0_10_12_ok : Covered (grp batch0 10) [190] :=
  run_ok (grp batch0 10) [190] chunk0_10_12 (by decide +kernel)


end Erdos151.Order67.Master.Price125
