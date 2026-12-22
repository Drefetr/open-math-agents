import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_10_1 : List Tree := [(.fork 0 3 (.fork 4 3 (.fork 1 3 (.fork 5 3 (.fork 3 3 (.fork 4 2 (.fork 1 2 (.fork 0 2 (.fork 5 2 (.fork 3 2 (.fork 2 3 (.fork 4 1 (.raw 2) (.fork 5 1 (.raw 2) (.fork 3 1 (.raw 2) (.raw 4)))) (.fork 0 1 (.raw 6) (.fork 4 1 (.raw 6) (.net 6)))) (.fork 1 1 (.fork 2 1 (.raw 2) (.raw 6)) (.net 4))) (.fork 3 2 (.fork 4 1 (.fork 2 1 (.raw 2) (.raw 6)) (.net 4)) (.net 7))) (.fork 2 1 (.net 2) (.fork 2 3 (.fork 5 2 (.raw 4) (.net 4)) (.net 6)))) (.fork 0 2 (.fork 3 2 (.fork 2 3 (.fork 3 1 (.fork 2 1 (.net 2) (.raw 9)) (.net 4)) (.net 6)) (.net 5)) (.net 4))) (.fork 0 2 (.fork 5 2 (.fork 2 3 (.fork 1 2 (.fork 5 1 (.fork 2 1 (.net 2) (.raw 7)) (.net 4)) (.net 5)) (.net 6)) (.net 5)) (.net 4))) (.fork 2 1 (.net 7) (.fork 0 1 (.net 7) (.fork 4 1 (.net 7) (.net 7))))) (.fork 2 1 (.net 9) (.fork 0 1 (.net 9) (.fork 1 1 (.net 9) (.net 9))))) (.fork 2 1 (.net 5) (.fork 0 2 (.fork 3 2 (.fork 4 2 (.fork 0 1 (.net 5) (.net 5)) (.net 5)) .paid) .paid))) (.fork 2 1 (.net 8) (.fork 0 2 (.fork 5 2 (.fork 1 2 (.fork 0 1 (.net 8) (.net 8)) (.net 8)) .paid) .paid))) (.fork 4 1 (.net 4) (.net 4)))]
theorem chunk0_10_1_ok : Covered (grp batch0 10) [63] :=
  run_ok (grp batch0 10) [63] chunk0_10_1 (by decide +kernel)

private def chunk0_10_2 : List Tree := [(.fork 2 3 (.fork 0 3 (.fork 6 3 (.fork 5 3 (.fork 2 2 (.fork 0 2 (.fork 4 3 (.fork 6 1 (.raw 2) (.fork 5 2 (.raw 2) (.raw 4))) (.fork 6 1 (.fork 5 1 .paid (.raw 8)) (.fork 5 1 (.raw 8) (.fork 2 1 (.raw 8) (.fork 6 2 (.raw 8) (.net 8)))))) (.fork 4 3 (.fork 6 1 (.fork 5 1 (.raw 2) (.raw 4)) (.raw 4)) (.net 8))) (.fork 4 3 (.fork 5 1 (.fork 6 1 .paid (.raw 6)) (.fork 6 1 (.raw 4) (.fork 0 2 (.raw 6) (.fork 6 2 (.raw 4) (.net 6))))) (.net 8))) (.fork 6 1 (.net 9) (.fork 2 2 (.fork 0 2 (.fork 4 3 (.raw 9) (.fork 0 1 (.fork 2 1 .paid .paid) .paid)) (.net 9)) (.net 9)))) (.fork 5 1 (.net 10) (.fork 2 2 (.fork 0 2 (.fork 2 1 (.fork 0 1 (.net 10) (.net 10)) (.net 10)) (.net 10)) (.net 10)))) (.fork 5 1 (.net 4) (.fork 6 1 (.net 4) (.fork 2 2 (.net 4) (.net 4))))) (.fork 6 1 (.net 6) (.fork 5 1 (.net 6) (.fork 0 2 (.net 6) (.net 6)))))]
theorem chunk0_10_2_ok : Covered (grp batch0 10) [117] :=
  run_ok (grp batch0 10) [117] chunk0_10_2 (by decide +kernel)

private def chunk0_10_3 : List Tree := [(.fork 1 3 (.fork 2 3 (.fork 0 3 (.fork 6 3 (.fork 5 3 (.fork 2 2 (.fork 0 2 (.fork 1 2 (.fork 6 2 (.fork 5 2 (.fork 4 3 (.fork 2 1 (.raw 2) (.fork 5 1 (.raw 2) (.fork 6 1 (.raw 2) (.raw 4)))) (.fork 1 1 (.raw 8) (.fork 2 1 (.raw 8) (.net 8)))) (.fork 2 1 (.fork 4 1 (.raw 2) (.raw 8)) (.net 5))) (.fork 5 2 (.fork 0 1 (.fork 4 1 (.raw 2) (.raw 8)) (.net 5)) (.net 9))) (.fork 4 1 (.net 2) (.fork 4 3 (.fork 6 2 (.raw 5) (.net 5)) (.net 8)))) (.fork 1 2 (.fork 6 2 (.fork 4 3 (.fork 6 1 (.fork 4 1 (.net 2) (.raw 9)) (.net 4)) (.net 8)) (.net 4)) (.net 4))) (.fork 1 2 (.fork 5 2 (.fork 4 3 (.fork 0 2 (.fork 5 1 (.fork 4 1 (.net 2) (.raw 10)) (.net 5)) (.net 4)) (.net 8)) (.net 4)) (.net 4))) (.fork 4 1 (.net 9) (.fork 1 1 (.net 9) (.fork 0 1 (.net 9) (.net 9))))) (.fork 4 1 (.net 10) (.fork 1 1 (.net 10) (.fork 2 1 (.net 10) (.net 10))))) (.fork 4 1 (.net 4) (.fork 1 2 (.fork 6 2 (.fork 2 2 (.fork 1 1 (.net 4) (.net 4)) (.net 4)) .paid) .paid))) (.fork 4 1 (.net 6) (.fork 1 2 (.fork 5 2 (.fork 0 2 (.fork 1 1 (.net 6) (.net 6)) (.net 6)) .paid) .paid))) (.fork 2 1 (.net 5) (.net 5)))]
theorem chunk0_10_3_ok : Covered (grp batch0 10) [119] :=
  run_ok (grp batch0 10) [119] chunk0_10_3 (by decide +kernel)

private def chunk0_10_4 : List Tree := [(.fork 6 3 (.fork 3 3 (.fork 4 3 (.fork 2 3 (.fork 6 2 (.fork 3 2 (.fork 5 3 (.fork 4 1 (.raw 2) (.fork 2 2 (.raw 2) (.raw 6))) (.fork 4 1 (.fork 2 1 .paid (.raw 9)) (.fork 2 1 (.raw 9) (.fork 6 1 (.raw 9) (.fork 4 2 (.raw 9) (.net 9)))))) (.fork 5 3 (.fork 2 1 (.fork 4 1 (.raw 2) (.raw 7)) (.raw 7)) (.net 9))) (.fork 5 3 (.fork 4 1 (.fork 2 1 .paid (.raw 10)) (.fork 2 1 (.raw 7) (.fork 3 2 (.raw 10) (.fork 4 2 (.raw 10) (.net 7))))) (.net 9))) (.fork 4 1 (.net 6) (.fork 6 2 (.fork 3 2 (.fork 5 3 (.raw 6) (.fork 6 1 (.fork 3 1 .paid .paid) .paid)) (.net 6)) (.net 6)))) (.fork 2 1 (.net 8) (.fork 6 2 (.fork 3 2 (.fork 3 1 (.fork 6 1 (.net 8) (.net 8)) (.net 8)) (.net 8)) (.net 8)))) (.fork 4 1 (.net 7) (.fork 2 1 (.net 7) (.fork 6 2 (.net 7) (.net 7))))) (.fork 2 1 (.net 10) (.fork 4 1 (.net 10) (.fork 3 2 (.net 10) (.net 10)))))]
theorem chunk0_10_4_ok : Covered (grp batch0 10) [124] :=
  run_ok (grp batch0 10) [124] chunk0_10_4 (by decide +kernel)


end Erdos151.Order67.Master.Price125
