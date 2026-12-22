import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_0_6 : List Tree := [(.fork 5 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 0 2 (.fork 2 3 (.fork 4 3 (.fork 3 3 (.fork 2 2 (.fork 5 3 (.fork 4 2 (.fork 3 2 (.fork 7 3 (.fork 6 3 (.fork 0 1 (.fork 5 2 (.fork 4 1 (.raw 6) (.fork 7 2 (.raw 6) (.net 6))) (.fork 2 1 (.net 7) (.net 7))) (.fork 5 2 (.fork 7 2 (.fork 6 2 (.raw 4) (.net 4)) (.net 4)) (.net 4))) (.fork 2 1 (.net 10) (.net 10))) (.fork 2 1 (.net 11) (.net 11))) (.fork 4 1 (.net 7) (.net 7))) (.fork 3 1 (.net 8) (.net 8))) (.fork 4 1 (.net 4) (.net 8))) (.fork 4 1 (.net 4) (.net 4))) (.net 7)) (.net 8)) (.net 6)) (.net 4)))))]
theorem chunk0_0_6_ok : Covered (grp batch0 0) [253] :=
  run_ok (grp batch0 0) [253] chunk0_0_6 (by decide +kernel)


end Erdos151.Order67.Master.Price125
