import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_19_5 : List Tree := [(.fork 4 3 (.fork 2 3 (.fork 1 3 (.fork 0 3 (.fork 7 2 (.fork 6 2 (.fork 5 2 (.fork 3 2 (.fork 4 2 (.fork 2 2 (.fork 1 2 (.fork 0 2 (.fork 7 1 (.fork 5 1 (.fork 4 1 (.fork 3 1 (.raw 5) (.fork 0 1 (.raw 5) (.fork 6 1 (.raw 4) (.net 4)))) (.fork 3 1 (.fork 0 1 (.raw 5) (.net 4)) (.fork 6 1 (.net 4) (.net 4)))) (.fork 1 1 (.fork 6 1 (.fork 2 1 (.raw 7) (.net 4)) (.net 4)) (.fork 6 1 (.net 4) (.net 4)))) (.fork 5 1 (.fork 4 1 (.fork 3 1 (.fork 0 1 (.raw 5) (.net 4)) (.net 4)) (.fork 3 1 (.net 6) (.net 4))) (.fork 4 1 (.fork 2 1 (.net 4) (.net 4)) (.net 4)))) (.fork 5 1 (.net 4) (.net 4))) (.fork 6 1 (.net 5) (.net 5))) (.fork 7 1 (.net 6) (.net 6))) (.fork 7 1 (.net 8) (.net 8))) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 5)) (.net 6)) (.net 8))]
theorem chunk0_19_5_ok : Covered (grp batch0 19) [255] :=
  run_ok (grp batch0 19) [255] chunk0_19_5 (by decide +kernel)

private def chunk0_20_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 2 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 5 2 (.fork 4 2 (.fork 2 2 (.fork 6 1 (.fork 1 1 (.net 4) (.net 4)) (.net 10)) (.net 6)) (.net 4)) (.net 4))))), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 3 (.fork 5 3 (.fork 4 3 (.fork 1 3 (.fork 7 2 (.fork 5 2 (.raw 5) (.fork 4 2 (.raw 5) (.net 8))) (.fork 5 2 (.fork 4 2 (.raw 5) (.net 8)) (.net 9))) (.fork 7 2 (.fork 5 2 (.raw 5) (.net 5)) (.net 5))) (.fork 7 2 (.fork 5 2 (.net 8) (.net 8)) (.net 8))) (.fork 7 2 (.fork 4 2 (.net 9) (.net 9)) (.net 9))) (.fork 5 2 (.fork 4 2 (.net 11) (.net 11)) (.net 11)))))))]
theorem chunk0_20_0_ok : Covered (grp batch0 20) [54, 55, 62, 63, 116, 117, 118, 119, 124, 125, 126, 127, 139, 143, 147, 151, 155, 159, 170, 171, 174, 175, 178] :=
  run_ok (grp batch0 20) [54, 55, 62, 63, 116, 117, 118, 119, 124, 125, 126, 127, 139, 143, 147, 151, 155, 159, 170, 171, 174, 175, 178] chunk0_20_0 (by decide +kernel)

private def chunk0_20_1 : List Tree := [(.fork 0 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 5 2 (.fork 0 3 (.fork 7 3 (.fork 4 3 (.fork 1 3 (.fork 4 2 (.fork 0 2 (.fork 7 2 (.raw 5) (.fork 1 2 (.raw 9) (.net 5))) (.raw 1)) (.raw 1)) (.net 5)) (.raw 1)) (.net 11)) (.raw 1)) (.raw 1)))))), (.fork 2 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 7 2 (.fork 2 3 (.fork 5 3 (.fork 4 3 (.fork 1 3 (.fork 1 2 (.fork 2 2 (.fork 5 2 (.raw 8) (.fork 4 2 (.raw 9) (.net 8))) (.raw 1)) (.raw 1)) (.raw 1)) (.net 8)) (.net 9)) (.raw 1)) (.raw 1)))))), (.fork 2 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 4 2 (.fork 1 2 (.fork 2 2 (.fork 0 2 (.net 9) (.fork 7 1 (.net 4) (.net 4))) (.fork 5 1 (.net 6) (.net 6))) (.net 4)) (.net 4))))))]
theorem chunk0_20_1_ok : Covered (grp batch0 20) [179, 182, 183] :=
  run_ok (grp batch0 20) [179, 182, 183] chunk0_20_1 (by decide +kernel)

private def chunk0_20_2 : List Tree := [(.fork 3 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 2 (.fork 3 3 (.fork 7 3 (.fork 5 3 (.fork 1 3 (.fork 5 2 (.fork 3 2 (.fork 7 2 (.raw 5) (.fork 1 2 (.raw 8) (.net 5))) (.raw 1)) (.raw 1)) (.net 5)) (.raw 1)) (.net 11)) (.raw 1)) (.raw 1)))))), (.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 3 (.fork 4 3 (.fork 3 3 (.fork 0 3 (.fork 5 2 (.fork 4 2 (.fork 3 2 (.fork 0 2 (.fork 7 3 (.fork 1 3 (.fork 7 2 (.fork 1 2 (.fork 5 1 (.raw 4) (.fork 0 1 (.raw 8) (.raw 1))) (.fork 5 1 (.fork 4 1 (.raw 4) (.fork 3 1 (.raw 4) (.raw 1))) (.fork 0 1 (.fork 3 1 (.raw 8) (.raw 1)) (.raw 1)))) (.fork 1 2 (.fork 5 1 (.fork 4 1 (.raw 4) (.fork 3 1 (.raw 4) (.raw 1))) (.fork 0 1 (.fork 3 1 (.raw 8) (.raw 1)) (.raw 1))) (.fork 5 1 (.net 4) (.net 5)))) (.fork 5 1 (.net 5) (.net 5))) (.fork 5 1 (.net 11) (.net 11))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))]
theorem chunk0_20_2_ok : Covered (grp batch0 20) [186, 187] :=
  run_ok (grp batch0 20) [186, 187] chunk0_20_2 (by decide +kernel)

private def chunk0_20_3 : List Tree := [(.fork 3 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 2 (.fork 1 2 (.fork 3 2 (.fork 2 2 (.net 8) (.fork 4 1 (.net 6) (.net 6))) (.fork 7 1 (.net 7) (.net 7))) (.net 5)) (.net 5)))))), (.fork 2 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 7 2 (.fork 5 2 (.fork 4 2 (.fork 2 3 (.fork 3 2 (.fork 0 2 (.fork 1 3 (.fork 1 2 (.fork 2 2 (.fork 7 1 (.fork 5 1 (.raw 4) (.fork 4 1 (.raw 7) (.net 8))) (.fork 5 1 (.fork 4 1 (.raw 4) (.net 4)) (.net 4))) (.fork 5 1 (.fork 4 1 (.fork 7 1 (.net 6) (.fork 0 1 (.fork 3 1 .paid .paid) .paid)) (.net 6)) (.net 6))) (.fork 2 2 (.fork 7 1 (.fork 3 1 (.net 4) (.net 4)) (.net 4)) (.net 6))) (.net 5)) (.net 4)) (.net 7)) (.net 6)) (.net 4)) (.net 4)) (.net 11)))), (.raw 1), (.raw 1), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk0_20_3_ok : Covered (grp batch0 20) [190, 191, 203, 207, 211, 215, 219] :=
  run_ok (grp batch0 20) [190, 191, 203, 207, 211, 215, 219] chunk0_20_3 (by decide +kernel)


end Erdos151.Order67.Master.Price125
