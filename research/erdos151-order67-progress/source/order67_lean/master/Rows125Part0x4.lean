import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_4_3 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 6 3 (.fork 4 3 (.fork 1 3 (.fork 7 2 (.fork 2 2 (.fork 5 3 (.fork 0 3 (.fork 6 2 (.fork 4 2 (.fork 1 2 (.fork 5 2 (.fork 0 2 (.fork 4 1 (.raw 5) (.fork 7 1 (.raw 5) (.fork 2 1 (.raw 5) (.net 6)))) (.fork 4 1 (.fork 7 1 (.raw 4) (.net 4)) (.fork 7 1 (.net 4) (.net 4)))) (.fork 0 2 (.fork 4 1 (.fork 2 1 (.raw 9) (.net 4)) (.fork 2 1 (.net 4) (.net 4))) (.net 4))) (.fork 7 1 (.net 5) (.net 5))) (.fork 7 1 (.net 8) (.net 8))) (.fork 2 1 (.net 10) (.net 10))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 8))) (.fork 7 1 (.net 4) (.net 4))) (.fork 2 1 (.net 4) (.net 4))) (.net 5)) (.net 8)) (.net 10)))), (.raw 1)]
theorem chunk0_4_3_ok : Covered (grp batch0 4) [247, 249] :=
  run_ok (grp batch0 4) [247, 249] chunk0_4_3 (by decide +kernel)

private def chunk0_4_4 : List Tree := [(.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 6 3 (.fork 4 2 (.fork 3 2 (.fork 1 2 (.fork 5 3 (.fork 7 3 (.fork 0 1 (.fork 5 2 (.fork 4 1 (.fork 6 2 (.raw 5) (.net 10)) (.fork 1 1 (.net 10) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.fork 1 1 (.net 11) (.net 11))) (.fork 4 1 (.net 4) (.net 8))) (.net 5)) (.net 7)) (.net 8)) (.net 10)))))]
theorem chunk0_4_4_ok : Covered (grp batch0 4) [251] :=
  run_ok (grp batch0 4) [251] chunk0_4_4 (by decide +kernel)

private def chunk0_4_5 : List Tree := [(.fork 5 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 0 2 (.fork 2 3 (.fork 6 3 (.fork 4 3 (.fork 3 3 (.fork 2 2 (.fork 5 3 (.fork 6 2 (.fork 4 2 (.fork 3 2 (.fork 7 3 (.fork 0 1 (.fork 5 2 (.fork 4 1 (.raw 6) (.fork 3 1 (.raw 6) (.fork 7 2 (.raw 6) (.net 4)))) (.fork 4 1 (.fork 7 2 (.raw 6) (.net 4)) (.fork 3 1 (.net 4) (.net 7)))) (.fork 5 2 (.fork 7 2 (.fork 4 1 (.raw 4) (.fork 3 1 (.raw 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4)))) (.fork 2 1 (.net 11) (.fork 6 1 (.net 11) (.net 11)))) (.fork 0 1 (.fork 4 1 (.net 7) (.net 7)) (.net 7))) (.fork 0 1 (.fork 3 1 (.net 8) (.net 8)) (.net 8))) (.fork 2 1 (.net 10) (.net 10))) (.fork 4 1 (.net 9) (.fork 3 1 (.net 8) (.net 9)))) (.fork 6 1 (.net 6) (.net 6))) (.net 7)) (.net 8)) (.net 10)) (.net 6)) (.net 4))))]
theorem chunk0_4_5_ok : Covered (grp batch0 4) [253] :=
  run_ok (grp batch0 4) [253] chunk0_4_5 (by decide +kernel)


end Erdos151.Order67.Master.Price125
