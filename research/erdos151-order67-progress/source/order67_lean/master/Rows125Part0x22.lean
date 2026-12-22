import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_15_2 : List Tree := [(.fork 2 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 1 3 (.fork 0 3 (.fork 6 3 (.fork 3 3 (.fork 5 3 (.fork 1 2 (.fork 0 2 (.fork 5 2 (.fork 6 2 (.fork 3 2 (.fork 2 3 (.fork 4 3 (.fork 1 1 (.fork 4 2 (.fork 6 1 (.raw 6) (.fork 2 2 (.raw 4) (.fork 0 1 (.net 6) .paid))) (.fork 0 1 (.fork 5 1 (.raw 6) (.net 4)) (.net 4))) (.fork 4 2 (.fork 0 1 (.fork 2 2 (.raw 5) (.fork 6 1 (.net 6) (.net 6))) (.net 4)) (.net 4))) (.fork 1 1 (.net 8) .paid)) (.fork 6 1 (.net 6) (.net 6))) (.fork 0 1 (.net 4) .paid)) (.fork 1 1 (.net 6) .paid)) (.fork 6 1 (.net 4) (.net 4))) (.net 4)) (.net 4)) (.net 9)) (.net 7)) (.net 10)) .paid) .paid))), (.fork 2 1 (.raw 1) (.raw 1))]
theorem chunk0_15_2_ok : Covered (grp batch0 15) [127, 143] :=
  run_ok (grp batch0 15) [127, 143] chunk0_15_2 (by decide +kernel)

private def chunk0_15_3 : List Tree := [(.fork 2 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 4 2 (.fork 7 3 (.fork 3 3 (.fork 1 3 (.fork 2 3 (.fork 0 3 (.fork 7 2 (.fork 3 2 (.fork 4 1 (.fork 2 2 (.raw 4) (.fork 0 2 (.raw 6) (.fork 7 1 (.fork 1 2 (.fork 3 1 .paid .paid) .paid) (.fork 1 2 (.fork 3 1 .paid .paid) .paid)))) (.fork 7 1 (.net 4) (.fork 3 1 (.net 4) (.net 4)))) (.fork 4 1 (.net 4) .paid)) (.fork 4 1 (.net 6) .paid)) (.net 4)) (.net 6)) (.net 5)) (.net 7)) (.net 11)) (.net 4))))), (.raw 1), (.raw 1), (.fork 2 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 3 3 (.fork 7 2 (.fork 4 2 (.fork 2 3 (.fork 5 3 (.fork 1 3 (.fork 5 2 (.fork 1 2 (.fork 2 2 (.raw 8) (.fork 7 1 (.raw 6) (.net 6))) (.fork 2 2 (.fork 3 2 (.raw 5) (.net 5)) (.net 6))) (.fork 1 2 (.fork 2 2 (.fork 3 2 (.raw 9) (.net 5)) (.net 6)) (.net 5))) (.net 5)) (.net 9)) (.net 6)) (.net 5)) (.net 6)) (.net 7))))))]
theorem chunk0_15_3_ok : Covered (grp batch0 15) [159, 174, 175, 190] :=
  run_ok (grp batch0 15) [159, 174, 175, 190] chunk0_15_3 (by decide +kernel)

private def chunk0_15_4 : List Tree := [(.fork 2 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 4 3 (.fork 0 3 (.fork 7 3 (.fork 5 3 (.fork 3 3 (.fork 4 2 (.fork 0 2 (.fork 3 2 (.fork 7 2 (.fork 5 2 (.fork 2 3 (.fork 1 3 (.fork 4 1 (.fork 1 2 (.fork 7 1 (.raw 6) (.fork 2 2 (.raw 4) (.fork 0 1 (.net 6) .paid))) (.fork 0 1 (.fork 3 1 (.raw 6) (.net 4)) (.net 4))) (.fork 1 2 (.fork 0 1 (.fork 2 2 (.raw 8) (.fork 7 1 (.net 6) (.net 6))) (.net 4)) (.net 4))) (.fork 4 1 (.net 5) .paid)) (.fork 7 1 (.net 6) (.net 6))) (.fork 0 1 (.net 4) .paid)) (.fork 4 1 (.net 6) .paid)) (.fork 7 1 (.net 4) (.net 4))) (.net 4)) (.net 4)) (.net 7)) (.net 9)) (.net 11)) .paid) .paid))), (.raw 1), (.raw 1), (.fork 0 2 (.raw 1) (.fork 7 1 (.raw 1) (.raw 1))), (.raw 1)]
theorem chunk0_15_4_ok : Covered (grp batch0 15) [191, 203, 207, 211, 215] :=
  run_ok (grp batch0 15) [191, 203, 207, 211, 215] chunk0_15_4 (by decide +kernel)

private def chunk0_15_5 : List Tree := [(.fork 0 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 7 3 (.fork 4 2 (.fork 3 2 (.fork 0 3 (.fork 6 3 (.fork 1 3 (.fork 6 2 (.fork 1 2 (.fork 0 2 (.raw 7) (.fork 3 1 (.raw 4) (.net 4))) (.fork 0 2 (.fork 7 2 (.raw 5) (.net 4)) (.net 4))) (.fork 1 2 (.fork 0 2 (.fork 7 2 (.raw 7) (.net 4)) (.net 4)) (.net 5))) (.net 5)) (.net 10)) (.net 4)) (.net 4)) (.net 4)) (.net 11))))))]
theorem chunk0_15_5_ok : Covered (grp batch0 15) [219] :=
  run_ok (grp batch0 15) [219] chunk0_15_5 (by decide +kernel)

private def chunk0_15_6 : List Tree := [(.fork 0 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 4 3 (.fork 2 3 (.fork 6 3 (.fork 3 3 (.fork 7 3 (.fork 4 2 (.fork 2 2 (.fork 7 2 (.fork 6 2 (.fork 3 2 (.fork 0 3 (.fork 1 3 (.fork 4 1 (.fork 1 2 (.fork 3 1 (.raw 4) (.fork 0 2 (.raw 6) (.fork 2 1 (.net 4) .paid))) (.fork 2 1 (.fork 7 1 (.raw 4) (.net 4)) (.net 4))) (.fork 1 2 (.fork 2 1 (.fork 0 2 (.raw 8) (.fork 3 1 (.net 4) (.net 4))) (.net 4)) (.net 4))) (.fork 4 1 (.net 5) .paid)) (.fork 3 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) .paid)) (.fork 2 1 (.net 4) .paid)) (.fork 3 1 (.net 4) (.net 5))) (.net 6)) (.net 4)) (.net 11)) (.net 7)) (.net 10)) .paid) .paid))), (.raw 1), (.raw 1), (.raw 1), (.fork 7 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 7 2 (.fork 3 2 (.fork 1 2 (.fork 6 1 (.net 4) (.fork 2 1 (.net 9) (.net 4))) (.net 4)) (.net 4)) (.net 4))))), (.raw 1)]
theorem chunk0_15_6_ok : Covered (grp batch0 15) [223, 234, 235, 238, 239, 241] :=
  run_ok (grp batch0 15) [223, 234, 235, 238, 239, 241] chunk0_15_6 (by decide +kernel)

private def chunk0_15_7 : List Tree := [(.fork 0 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 6 3 (.fork 5 2 (.fork 1 2 (.fork 0 3 (.fork 7 3 (.fork 4 3 (.fork 7 2 (.fork 4 2 (.fork 0 2 (.raw 5) (.fork 5 1 (.raw 4) (.net 4))) (.fork 0 2 (.fork 6 2 (.raw 8) (.net 4)) (.net 4))) (.fork 4 2 (.fork 0 2 (.fork 6 2 (.raw 9) (.net 4)) (.net 4)) (.net 8))) (.net 8)) (.net 11)) (.net 4)) (.net 4)) (.net 4)) (.net 10)))))), (.raw 1)]
theorem chunk0_15_7_ok : Covered (grp batch0 15) [243, 245] :=
  run_ok (grp batch0 15) [243, 245] chunk0_15_7 (by decide +kernel)


end Erdos151.Order67.Master.Price125
