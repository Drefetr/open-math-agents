import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_19_0 : List Tree := [(.fork 4 1 (.raw 1) (.raw 1)), (.raw 1), (.fork 2 1 (.raw 1) (.raw 1)), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 4 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 1 2 (.fork 0 2 (.fork 5 2 (.fork 6 2 (.fork 3 2 (.fork 4 3 (.fork 2 3 (.fork 1 1 (.fork 0 1 (.fork 5 1 (.fork 4 2 (.raw 6) (.fork 3 1 (.net 8) (.net 8))) (.fork 6 1 (.fork 3 1 (.net 4) (.net 4)) (.net 4))) (.fork 3 1 (.net 4) (.net 4))) (.fork 0 1 (.fork 6 1 (.net 4) (.net 5)) (.net 4))) (.net 6)) (.net 8)) (.net 7)) (.net 6)) (.net 4)) (.net 4)) (.net 5)))), (.fork 2 1 (.raw 1) (.raw 1)), (.raw 1), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk0_19_0_ok : Covered (grp batch0 19) [62, 63, 117, 119, 124, 125, 126, 127, 143, 159, 174, 175, 190] :=
  run_ok (grp batch0 19) [62, 63, 117, 119, 124, 125, 126, 127, 143, 159, 174, 175, 190] chunk0_19_0 (by decide +kernel)

private def chunk0_19_1 : List Tree := [(.fork 2 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 4 2 (.fork 0 2 (.fork 3 2 (.fork 7 2 (.fork 5 2 (.fork 2 3 (.fork 1 3 (.fork 4 1 (.fork 0 1 (.fork 3 1 (.fork 2 2 (.raw 5) (.fork 7 1 (.net 6) (.net 6))) (.fork 7 1 (.fork 5 1 (.net 4) (.net 4)) (.net 4))) (.fork 5 1 (.net 4) (.net 4))) (.fork 0 1 (.fork 7 1 (.net 4) (.net 6)) (.net 4))) (.net 5)) (.net 6)) (.net 5)) (.net 6)) (.net 4)) (.net 4)) (.net 8)))), (.raw 1), (.raw 1), (.fork 4 1 (.raw 1) (.raw 1)), (.raw 1), (.raw 1), (.fork 1 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 4 2 (.fork 2 2 (.fork 7 2 (.fork 6 2 (.fork 3 2 (.fork 1 3 (.fork 0 3 (.fork 4 1 (.fork 2 1 (.fork 7 1 (.fork 1 2 (.raw 4) (.fork 6 1 (.net 5) (.net 5))) (.fork 6 1 (.fork 3 1 (.net 4) (.net 5)) (.net 4))) (.fork 6 1 (.net 4) (.net 5))) (.fork 2 1 (.fork 3 1 (.net 4) (.net 4)) (.net 4))) (.net 4)) (.net 5)) (.net 4)) (.net 5)) (.net 4)) (.net 6)) (.net 8))))]
theorem chunk0_19_1_ok : Covered (grp batch0 19) [191, 203, 207, 211, 215, 219, 223, 232, 233, 234] :=
  run_ok (grp batch0 19) [191, 203, 207, 211, 215, 219, 223, 232, 233, 234] chunk0_19_1 (by decide +kernel)

private def chunk0_19_2 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.fork 7 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 6 2 (.fork 5 2 (.fork 2 2 (.fork 1 2 (.fork 0 2 (.fork 7 3 (.fork 3 3 (.fork 7 2 (.fork 3 2 (.fork 6 1 (.fork 2 1 (.raw 4) (.fork 0 1 (.raw 5) (.net 4))) (.fork 2 1 (.fork 5 1 (.raw 4) (.net 9)) (.net 4))) (.fork 6 1 (.net 7) (.net 4))) (.fork 5 1 (.net 11) (.net 4))) (.net 7)) (.net 11)) (.net 4)) (.net 5)) (.net 6)) (.net 4)) (.net 4)))), (.raw 1), (.raw 1), (.raw 1), (.fork 4 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 2 2 (.fork 1 2 (.fork 6 2 (.fork 7 2 (.fork 5 2 (.fork 4 3 (.fork 0 3 (.fork 2 1 (.fork 1 1 (.fork 6 1 (.fork 4 2 (.raw 4) (.fork 7 1 (.net 8) (.net 8))) (.fork 7 1 (.fork 5 1 (.net 4) (.net 5)) (.net 4))) (.fork 5 1 (.net 4) (.net 4))) (.fork 1 1 (.fork 7 1 (.net 4) (.net 6)) (.net 4))) (.net 4)) (.net 8)) (.net 4)) (.net 8)) (.net 4)) (.net 5)) (.net 6)))), (.raw 1)]
theorem chunk0_19_2_ok : Covered (grp batch0 19) [235, 236, 237, 238, 239, 241, 243, 245, 247, 248, 249] :=
  run_ok (grp batch0 19) [235, 236, 237, 238, 239, 241, 243, 245, 247, 248, 249] chunk0_19_2 (by decide +kernel)

private def chunk0_19_3 : List Tree := [(.raw 1), (.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 5 2 (.fork 3 2 (.fork 4 2 (.fork 1 2 (.fork 0 2 (.fork 7 3 (.fork 6 3 (.fork 7 2 (.fork 6 2 (.fork 5 1 (.fork 1 1 (.raw 4) (.fork 4 1 (.raw 4) (.net 4))) (.fork 1 1 (.fork 3 1 (.raw 4) (.net 7)) (.net 4))) (.fork 3 1 (.net 10) (.net 4))) (.fork 5 1 (.net 11) (.net 4))) (.net 10)) (.net 11)) (.net 4)) (.net 5)) (.net 8)) (.net 4)) (.net 4)))), (.raw 1), (.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 7 2 (.fork 3 2 (.fork 4 2 (.fork 2 2 (.fork 0 2 (.fork 6 3 (.fork 5 3 (.fork 6 2 (.fork 5 2 (.fork 7 1 (.fork 2 1 (.raw 4) (.fork 0 1 (.raw 6) (.net 4))) (.fork 2 1 (.fork 3 1 (.raw 4) (.net 7)) (.net 4))) (.fork 7 1 (.net 9) (.net 4))) (.fork 3 1 (.net 10) (.net 4))) (.net 9)) (.net 10)) (.net 4)) (.net 6)) (.net 8)) (.net 4)) (.net 4))))]
theorem chunk0_19_3_ok : Covered (grp batch0 19) [250, 251, 252, 253] :=
  run_ok (grp batch0 19) [250, 251, 252, 253] chunk0_19_3 (by decide +kernel)

private def chunk0_19_4 : List Tree := [(.fork 5 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 7 2 (.fork 6 2 (.fork 4 2 (.fork 2 2 (.fork 1 2 (.fork 5 3 (.fork 3 3 (.fork 5 2 (.fork 3 2 (.fork 7 1 (.fork 4 1 (.raw 5) (.fork 1 1 (.raw 6) (.net 5))) (.fork 4 1 (.fork 6 1 (.raw 5) (.net 10)) (.net 5))) (.fork 6 1 (.net 7) (.net 5))) (.fork 7 1 (.net 9) (.net 5))) (.net 7)) (.net 9)) (.net 5)) (.net 6)) (.net 8)) (.net 5)) (.net 5))))]
theorem chunk0_19_4_ok : Covered (grp batch0 19) [254] :=
  run_ok (grp batch0 19) [254] chunk0_19_4 (by decide +kernel)


end Erdos151.Order67.Master.Price125
