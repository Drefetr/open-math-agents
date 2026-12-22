import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_7_0 : List Tree := [(.fork 3 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 6 3 (.fork 0 3 (.fork 5 3 (.fork 1 3 (.fork 5 2 (.fork 1 2 (.fork 6 2 (.fork 0 2 (.fork 3 3 (.fork 2 3 (.fork 5 1 (.fork 0 1 (.fork 6 1 (.raw 2) (.raw 6)) (.raw 6)) (.fork 6 1 (.raw 4) (.fork 3 2 (.raw 4) (.net 4)))) (.fork 6 1 (.raw 6) (.fork 0 1 (.raw 6) (.net 6)))) (.fork 6 1 (.net 7) (.fork 0 1 (.net 7) (.net 7)))) (.fork 6 1 (.net 4) (.net 4))) (.fork 0 1 (.net 10) (.net 4))) (.fork 3 3 (.fork 2 3 (.fork 0 1 (.fork 3 2 (.raw 10) (.net 4)) (.net 4)) (.net 6)) (.net 7))) (.fork 3 3 (.fork 2 3 (.fork 1 2 (.fork 6 1 (.fork 3 2 (.raw 4) (.net 4)) (.net 4)) (.raw 1)) (.net 6)) (.net 7))) (.fork 6 1 (.net 5) (.raw 1))) (.fork 0 1 (.net 9) (.raw 1))) (.net 4)) (.net 10))))]
theorem chunk0_7_0_ok : Covered (grp batch0 7) [46, 47, 110, 111, 209, 213, 217] :=
  run_ok (grp batch0 7) [46, 47, 110, 111, 209, 213, 217] chunk0_7_0 (by decide +kernel)

private def chunk0_7_1 : List Tree := [(.fork 6 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 3 3 (.fork 2 3 (.fork 7 3 (.fork 4 3 (.fork 7 2 (.fork 4 2 (.fork 3 2 (.fork 2 2 (.fork 6 3 (.fork 0 3 (.fork 7 1 (.fork 2 1 (.fork 3 1 (.raw 2) (.raw 4)) (.raw 4)) (.fork 3 1 (.raw 4) (.fork 6 2 (.raw 6) (.net 6)))) (.fork 3 1 (.raw 4) (.fork 2 1 (.raw 4) (.net 4)))) (.fork 3 1 (.net 10) (.fork 2 1 (.net 10) (.net 10)))) (.fork 3 1 (.net 6) (.net 6))) (.fork 2 1 (.net 7) (.net 6))) (.fork 6 3 (.fork 0 3 (.fork 2 1 (.fork 6 2 (.raw 7) (.net 4)) (.net 6)) (.net 4)) (.net 10))) (.fork 6 3 (.fork 0 3 (.fork 4 2 (.fork 3 1 (.fork 6 2 (.raw 6) (.net 4)) (.net 6)) (.raw 1)) (.net 4)) (.net 10))) (.fork 3 1 (.net 8) (.raw 1))) (.fork 2 1 (.net 11) (.raw 1))) (.net 6)) (.net 7))))]
theorem chunk0_7_1_ok : Covered (grp batch0 7) [221] :=
  run_ok (grp batch0 7) [221] chunk0_7_1 (by decide +kernel)

private def chunk0_8_0 : List Tree := [(.fork 4 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 2 (.fork 5 2 (.fork 4 3 (.fork 2 3 (.fork 1 3 (.fork 0 3 (.fork 4 2 (.fork 2 2 (.fork 1 2 (.raw 9) (.fork 0 2 (.raw 9) (.net 4))) (.fork 1 2 (.fork 0 2 (.raw 9) (.raw 1)) (.net 4))) (.fork 2 2 (.fork 1 2 (.fork 0 2 (.raw 9) (.net 4)) (.raw 1)) (.net 4))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))))]
theorem chunk0_8_0_ok : Covered (grp batch0 8) [55, 151, 183] :=
  run_ok (grp batch0 8) [55, 151, 183] chunk0_8_0 (by decide +kernel)

private def chunk0_9_0 : List Tree := [(.fork 5 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 7 3 (.fork 0 3 (.fork 4 3 (.fork 3 3 (.fork 4 2 (.fork 3 2 (.fork 7 2 (.fork 0 2 (.fork 5 3 (.fork 2 3 (.fork 4 1 (.fork 7 1 (.fork 0 1 (.raw 2) (.raw 4)) (.raw 6)) (.fork 0 1 (.raw 6) (.fork 5 2 (.raw 4) (.net 4)))) (.fork 7 1 (.raw 6) (.fork 0 1 (.raw 6) (.net 6)))) (.fork 7 1 (.net 9) (.fork 0 1 (.net 9) (.net 9)))) (.fork 7 1 (.net 4) (.net 4))) (.fork 0 1 (.net 11) (.net 4))) (.fork 5 3 (.fork 2 3 (.fork 7 1 (.fork 5 2 (.raw 4) (.net 4)) (.net 4)) (.net 6)) (.net 9))) (.fork 5 3 (.fork 2 3 (.fork 3 2 (.fork 0 1 (.fork 5 2 (.raw 11) (.net 4)) (.net 4)) (.raw 1)) (.net 6)) (.net 9))) (.fork 0 1 (.net 7) (.raw 1))) (.fork 7 1 (.net 8) (.raw 1))) (.net 4)) (.net 11))))]
theorem chunk0_9_0_ok : Covered (grp batch0 9) [60, 61, 188, 189, 195, 199, 227] :=
  run_ok (grp batch0 9) [60, 61, 188, 189, 195, 199, 227] chunk0_9_0 (by decide +kernel)

private def chunk0_9_1 : List Tree := [(.fork 7 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 5 3 (.fork 2 3 (.fork 6 3 (.fork 1 3 (.fork 6 2 (.fork 1 2 (.fork 5 2 (.fork 2 2 (.fork 7 3 (.fork 0 3 (.fork 6 1 (.fork 2 1 (.fork 5 1 (.raw 2) (.raw 4)) (.raw 4)) (.fork 5 1 (.raw 4) (.fork 7 2 (.raw 6) (.net 6)))) (.fork 5 1 (.raw 4) (.fork 2 1 (.raw 4) (.net 4)))) (.fork 5 1 (.net 11) (.fork 2 1 (.net 11) (.net 11)))) (.fork 5 1 (.net 6) (.net 6))) (.fork 2 1 (.net 9) (.net 6))) (.fork 7 3 (.fork 0 3 (.fork 2 1 (.fork 7 2 (.raw 9) (.net 4)) (.net 6)) (.net 4)) (.net 11))) (.fork 7 3 (.fork 0 3 (.fork 1 2 (.fork 5 1 (.fork 7 2 (.raw 6) (.net 4)) (.net 6)) (.raw 1)) (.net 4)) (.net 11))) (.fork 5 1 (.net 5) (.raw 1))) (.fork 2 1 (.net 10) (.raw 1))) (.net 6)) (.net 9))))]
theorem chunk0_9_1_ok : Covered (grp batch0 9) [231] :=
  run_ok (grp batch0 9) [231] chunk0_9_1 (by decide +kernel)

private def chunk0_10_0 : List Tree := [(.fork 4 3 (.fork 1 3 (.fork 5 3 (.fork 3 3 (.fork 4 2 (.fork 1 2 (.fork 2 3 (.fork 5 1 (.raw 2) (.fork 3 2 (.raw 2) (.raw 5))) (.fork 5 1 (.fork 3 1 .paid (.raw 6)) (.fork 3 1 (.raw 6) (.fork 4 1 (.raw 6) (.fork 5 2 (.raw 6) (.net 6)))))) (.fork 2 3 (.fork 3 1 (.fork 5 1 (.raw 2) (.raw 5)) (.raw 5)) (.net 6))) (.fork 2 3 (.fork 5 1 (.fork 3 1 .paid (.raw 8)) (.fork 3 1 (.raw 5) (.fork 1 2 (.raw 8) (.fork 5 2 (.raw 8) (.net 5))))) (.net 6))) (.fork 5 1 (.net 7) (.fork 4 2 (.fork 1 2 (.fork 2 3 (.raw 7) (.fork 4 1 (.fork 1 1 .paid .paid) .paid)) (.net 7)) (.net 7)))) (.fork 3 1 (.net 9) (.fork 4 2 (.fork 1 2 (.fork 1 1 (.fork 4 1 (.net 9) (.net 9)) (.net 9)) (.net 9)) (.net 9)))) (.fork 5 1 (.net 5) (.fork 3 1 (.net 5) (.fork 4 2 (.net 5) (.net 5))))) (.fork 3 1 (.net 8) (.fork 5 1 (.net 8) (.fork 1 2 (.net 8) (.net 8)))))]
theorem chunk0_10_0_ok : Covered (grp batch0 10) [62] :=
  run_ok (grp batch0 10) [62] chunk0_10_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
