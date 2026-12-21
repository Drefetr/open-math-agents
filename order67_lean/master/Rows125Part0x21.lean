import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_11_1 : List Tree := [(.fork 3 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 6 3 (.fork 4 3 (.fork 7 3 (.fork 2 3 (.fork 7 2 (.fork 2 2 (.fork 6 2 (.fork 4 2 (.fork 3 3 (.fork 1 3 (.fork 7 1 (.fork 4 1 (.fork 6 1 (.raw 2) (.raw 5)) (.raw 5)) (.fork 6 1 (.raw 5) (.fork 3 2 (.raw 8) (.net 8)))) (.fork 6 1 (.raw 5) (.fork 4 1 (.raw 5) (.net 5)))) (.fork 6 1 (.net 7) (.fork 4 1 (.net 7) (.net 7)))) (.fork 6 1 (.net 8) (.net 8))) (.fork 4 1 (.net 10) (.net 8))) (.fork 3 3 (.fork 1 3 (.fork 4 1 (.fork 3 2 (.raw 10) (.net 5)) (.net 8)) (.net 5)) (.net 7))) (.fork 3 3 (.fork 1 3 (.fork 2 2 (.fork 6 1 (.fork 3 2 (.raw 8) (.net 5)) (.net 8)) (.raw 1)) (.net 5)) (.net 7))) (.fork 6 1 (.net 6) (.raw 1))) (.fork 4 1 (.net 11) (.raw 1))) (.net 8)) (.net 10))))]
theorem chunk0_11_1_ok : Covered (grp batch0 11) [222] :=
  run_ok (grp batch0 11) [222] chunk0_11_1 (by decide +kernel)

private def chunk0_12_0 : List Tree := [(.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 3 (.fork 4 3 (.fork 3 3 (.fork 0 3 (.fork 3 2 (.fork 0 2 (.fork 5 2 (.fork 4 2 (.fork 7 3 (.fork 1 3 (.fork 3 1 (.fork 4 1 (.fork 5 1 (.raw 2) (.raw 5)) (.raw 5)) (.fork 5 1 (.raw 5) (.fork 7 2 (.raw 8) (.net 8)))) (.fork 5 1 (.raw 5) (.fork 4 1 (.raw 5) (.net 5)))) (.fork 5 1 (.net 11) (.fork 4 1 (.net 11) (.net 11)))) (.fork 5 1 (.net 8) (.net 8))) (.fork 4 1 (.net 9) (.net 8))) (.fork 7 3 (.fork 1 3 (.fork 4 1 (.fork 7 2 (.raw 9) (.net 4)) (.net 8)) (.net 5)) (.net 11))) (.fork 7 3 (.fork 1 3 (.fork 0 2 (.fork 5 1 (.fork 7 2 (.raw 8) (.net 4)) (.net 8)) (.raw 1)) (.net 5)) (.net 11))) (.fork 5 1 (.net 4) (.raw 1))) (.fork 4 1 (.net 7) (.raw 1))) (.net 8)) (.net 9))))]
theorem chunk0_12_0_ok : Covered (grp batch0 12) [116, 118, 139, 155, 171, 187, 244] :=
  run_ok (grp batch0 12) [116, 118, 139, 155, 171, 187, 244] chunk0_12_0 (by decide +kernel)

private def chunk0_12_1 : List Tree := [(.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 3 (.fork 1 3 (.fork 6 3 (.fork 2 3 (.fork 6 2 (.fork 2 2 (.fork 7 2 (.fork 1 2 (.fork 5 3 (.fork 4 3 (.fork 6 1 (.fork 1 1 (.fork 7 1 (.raw 2) (.raw 8)) (.raw 8)) (.fork 7 1 (.raw 5) (.fork 5 2 (.raw 5) (.net 5)))) (.fork 7 1 (.raw 8) (.fork 1 1 (.raw 8) (.net 8)))) (.fork 7 1 (.net 9) (.fork 1 1 (.net 9) (.net 9)))) (.fork 7 1 (.net 5) (.net 5))) (.fork 1 1 (.net 11) (.net 5))) (.fork 5 3 (.fork 4 3 (.fork 1 1 (.fork 5 2 (.raw 11) (.net 5)) (.net 5)) (.net 8)) (.net 9))) (.fork 5 3 (.fork 4 3 (.fork 2 2 (.fork 7 1 (.fork 5 2 (.raw 5) (.net 5)) (.net 5)) (.raw 1)) (.net 8)) (.net 9))) (.fork 7 1 (.net 6) (.raw 1))) (.fork 1 1 (.net 10) (.raw 1))) (.net 5)) (.net 11))))]
theorem chunk0_12_1_ok : Covered (grp batch0 12) [246] :=
  run_ok (grp batch0 12) [246] chunk0_12_1 (by decide +kernel)

private def chunk0_13_0 : List Tree := [(.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 2 2 (.fork 0 2 (.fork 7 3 (.fork 6 3 (.fork 5 3 (.fork 3 3 (.fork 7 2 (.fork 6 2 (.fork 5 2 (.raw 4) (.fork 3 2 (.raw 4) (.net 4))) (.fork 5 2 (.fork 3 2 (.raw 4) (.raw 1)) (.net 4))) (.fork 6 2 (.fork 5 2 (.fork 3 2 (.raw 4) (.net 4)) (.raw 1)) (.net 4))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))))]
theorem chunk0_13_0_ok : Covered (grp batch0 13) [233, 236, 237] :=
  run_ok (grp batch0 13) [233, 236, 237] chunk0_13_0 (by decide +kernel)

private def chunk0_14_0 : List Tree := [(.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 4 2 (.fork 1 2 (.fork 7 3 (.fork 6 3 (.fork 5 3 (.fork 3 3 (.fork 7 2 (.fork 6 2 (.fork 5 2 (.raw 5) (.fork 3 2 (.raw 5) (.net 5))) (.fork 5 2 (.fork 3 2 (.raw 5) (.raw 1)) (.net 5))) (.fork 6 2 (.fork 5 2 (.fork 3 2 (.raw 5) (.net 5)) (.raw 1)) (.net 5))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))))]
theorem chunk0_14_0_ok : Covered (grp batch0 14) [234, 248, 250] :=
  run_ok (grp batch0 14) [234, 248, 250] chunk0_14_0 (by decide +kernel)

private def chunk0_15_0 : List Tree := [(.fork 2 2 (.raw 1) (.fork 5 1 (.raw 1) (.raw 1))), (.raw 1), (.fork 2 1 (.raw 1) (.raw 1)), (.fork 2 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 1 2 (.fork 6 3 (.fork 5 3 (.fork 4 3 (.fork 2 3 (.fork 0 3 (.fork 6 2 (.fork 5 2 (.fork 1 1 (.fork 2 2 (.raw 4) (.fork 0 2 (.raw 6) (.fork 6 1 (.fork 4 2 (.fork 5 1 .paid .paid) .paid) (.fork 4 2 (.fork 5 1 .paid .paid) .paid)))) (.fork 6 1 (.net 4) (.fork 5 1 (.net 4) (.net 4)))) (.fork 1 1 (.net 4) .paid)) (.fork 1 1 (.net 6) .paid)) (.net 4)) (.net 6)) (.net 8)) (.net 9)) (.net 10)) (.net 4))))), (.raw 1), (.raw 1)]
theorem chunk0_15_0_ok : Covered (grp batch0 15) [62, 63, 117, 119, 124, 125] :=
  run_ok (grp batch0 15) [62, 63, 117, 119, 124, 125] chunk0_15_0 (by decide +kernel)

private def chunk0_15_1 : List Tree := [(.fork 2 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 5 3 (.fork 6 2 (.fork 1 2 (.fork 2 3 (.fork 4 3 (.fork 3 3 (.fork 4 2 (.fork 3 2 (.fork 2 2 (.raw 5) (.fork 6 1 (.raw 6) (.net 6))) (.fork 2 2 (.fork 5 2 (.raw 7) (.net 5)) (.net 6))) (.fork 3 2 (.fork 2 2 (.fork 5 2 (.raw 8) (.net 5)) (.net 6)) (.net 7))) (.net 7)) (.net 8)) (.net 6)) (.net 5)) (.net 6)) (.net 9))))))]
theorem chunk0_15_1_ok : Covered (grp batch0 15) [126] :=
  run_ok (grp batch0 15) [126] chunk0_15_1 (by decide +kernel)


end Erdos151.Order67.Master.Price125
