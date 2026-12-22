import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk9_19_0 : List Tree := [(.fork 6 2 (.raw 6) (.fork 2 2 (.raw 10) (.fork 0 3 (.fork 6 3 (.raw 6) (.raw 10)) (.net 4)))), (.fork 6 3 (.fork 1 3 (.fork 2 3 (.fork 0 2 (.raw 5) (.fork 1 1 (.raw 4) (.fork 6 2 (.fork 2 2 (.raw 5) (.fork 5 3 (.raw 4) (.net 4))) (.net 4)))) (.fork 0 3 (.fork 1 1 (.raw 6) (.fork 5 3 (.net 6) (.net 4))) (.net 4))) (.fork 0 3 (.net 5) (.net 4))) (.net 10)), (.fork 0 3 (.fork 3 2 (.fork 6 3 (.fork 2 3 (.fork 3 1 (.raw 4) (.fork 5 3 (.raw 4) (.net 9))) (.fork 3 1 (.net 6) (.net 6))) (.fork 3 1 (.net 10) (.net 10))) (.fork 5 1 .paid (.fork 6 1 .paid (.fork 0 1 .paid .paid)))) (.net 4)), (.fork 0 3 (.fork 2 3 (.fork 1 2 (.fork 5 2 (.net 4) (.fork 0 1 (.net 9) (.fork 3 1 (.net 4) (.net 4)))) (.net 4)) (.net 6)) (.net 4))]
theorem chunk9_19_0_ok : Covered (grp batch9 19) [101, 103, 109, 111] :=
  run_ok (grp batch9 19) [101, 103, 109, 111] chunk9_19_0 (by decide +kernel)

private def chunk9_19_1 : List Tree := [(.fork 0 3 (.fork 4 2 (.fork 6 3 (.fork 2 3 (.fork 4 1 (.raw 4) (.fork 5 3 (.raw 4) (.net 9))) (.fork 4 1 (.net 6) (.net 6))) (.fork 4 1 (.net 10) (.net 10))) (.fork 5 1 .paid (.fork 6 1 .paid (.fork 0 1 .paid .paid)))) (.net 4)), (.fork 0 3 (.fork 2 3 (.fork 1 2 (.fork 5 2 (.net 4) (.fork 0 1 (.net 9) (.fork 4 1 (.net 4) (.net 4)))) (.net 4)) (.net 6)) (.net 4)), (.fork 6 1 (.net 9) (.fork 0 1 (.net 5) (.net 5))), (.fork 2 2 (.net 5) (.net 5)), (.fork 7 3 (.fork 2 3 (.fork 7 2 (.fork 6 2 (.raw 6) (.fork 2 1 (.raw 10) (.fork 0 3 (.fork 2 2 (.raw 10) (.raw 6)) (.net 4)))) (.fork 0 2 (.raw 11) (.fork 6 2 (.net 11) .paid))) (.net 6)) (.net 11))]
theorem chunk9_19_1_ok : Covered (grp batch9 19) [117, 119, 125, 127, 229] :=
  run_ok (grp batch9 19) [117, 119, 125, 127, 229] chunk9_19_1 (by decide +kernel)

private def chunk9_19_2 : List Tree := [(.fork 6 3 (.fork 2 3 (.fork 1 2 (.fork 7 2 (.fork 6 2 (.fork 2 2 (.fork 5 3 (.raw 4) (.fork 7 1 (.raw 4) (.net 4))) (.fork 7 1 (.net 6) .paid)) (.fork 1 1 (.net 4) (.net 4))) (.fork 5 1 .paid (.fork 0 1 (.fork 1 1 .paid .paid) (.net 4)))) (.net 4)) (.net 6)) (.net 10)), (.fork 0 3 (.fork 7 2 (.fork 6 3 (.fork 2 2 (.fork 3 1 (.raw 4) (.fork 5 3 (.net 4) (.net 9))) (.net 4)) (.net 10)) (.net 11)) (.net 4)), (.fork 7 1 (.net 4) (.net 4)), (.fork 0 3 (.fork 7 2 (.fork 6 3 (.fork 2 2 (.fork 4 1 (.raw 4) (.fork 5 3 (.net 4) (.net 9))) (.net 4)) (.net 10)) (.net 11)) (.net 4)), (.fork 7 1 (.net 4) (.net 4)), (.net 6), .paid, (.fork 8 2 (.raw 5) (.fork 1 2 (.raw 12) (.fork 5 3 (.fork 8 3 (.raw 5) (.raw 12)) (.net 9))))]
theorem chunk9_19_2_ok : Covered (grp batch9 19) [231, 237, 239, 245, 247, 253, 255, 291] :=
  run_ok (grp batch9 19) [231, 237, 239, 245, 247, 253, 255, 291] chunk9_19_2 (by decide +kernel)

private def chunk9_19_3 : List Tree := [(.fork 8 3 (.fork 2 3 (.fork 1 3 (.fork 5 2 (.raw 6) (.fork 2 1 (.raw 9) (.fork 8 2 (.fork 1 2 (.raw 6) (.fork 0 3 (.raw 9) (.net 4))) (.net 4)))) (.fork 5 3 (.fork 2 1 (.raw 5) (.fork 0 3 (.net 5) (.net 4))) (.net 5))) (.fork 5 3 (.net 6) (.net 4))) (.net 12)), (.fork 5 3 (.fork 3 2 (.fork 8 3 (.fork 1 3 (.fork 3 1 (.raw 9) (.fork 0 3 (.raw 9) (.net 4))) (.fork 3 1 (.net 5) (.net 5))) (.fork 3 1 (.net 12) (.net 12))) (.fork 0 1 .paid (.fork 8 1 .paid (.fork 0 2 (.fork 1 1 (.fork 3 3 (.fork 5 1 .paid (.raw 12)) .paid) .paid) .paid)))) (.net 4)), (.fork 5 3 (.fork 1 3 (.fork 2 2 (.fork 0 2 (.net 9) (.fork 5 1 (.net 4) (.fork 3 1 (.net 4) (.net 4)))) (.net 4)) (.net 5)) (.net 4))]
theorem chunk9_19_3_ok : Covered (grp batch9 19) [295, 299, 303] :=
  run_ok (grp batch9 19) [295, 299, 303] chunk9_19_3 (by decide +kernel)

private def chunk9_19_4 : List Tree := [(.fork 5 3 (.fork 4 2 (.fork 8 3 (.fork 1 3 (.fork 4 1 (.raw 9) (.fork 0 3 (.raw 9) (.net 4))) (.fork 4 1 (.net 5) (.net 5))) (.fork 4 1 (.net 12) (.net 12))) (.fork 0 1 .paid (.fork 8 1 .paid (.fork 0 2 (.fork 1 1 (.fork 4 3 (.fork 5 1 .paid (.raw 12)) .paid) .paid) .paid)))) (.net 4)), (.fork 5 3 (.fork 1 3 (.fork 2 2 (.fork 0 2 (.net 9) (.fork 5 1 (.net 4) (.fork 4 1 (.net 4) (.net 4)))) (.net 4)) (.net 5)) (.net 4)), (.fork 8 1 (.net 4) (.fork 5 1 (.net 4) (.net 4))), (.fork 1 2 (.net 4) (.net 4)), (.fork 8 3 (.fork 1 3 (.fork 6 3 (.fork 6 2 (.fork 8 1 (.raw 5) (.fork 1 1 (.raw 12) (.fork 6 1 (.net 5) (.fork 8 2 (.net 5) (.net 4))))) (.fork 0 3 (.net 5) .paid)) (.fork 0 1 .paid (.fork 5 1 (.fork 0 2 (.fork 1 1 (.fork 8 1 .paid (.raw 12)) .paid) .paid) (.net 4)))) (.net 5)) (.net 12))]
theorem chunk9_19_4_ok : Covered (grp batch9 19) [307, 311, 315, 319, 355] :=
  run_ok (grp batch9 19) [307, 311, 315, 319, 355] chunk9_19_4 (by decide +kernel)


end Erdos151.Order67.Master.Price125
