import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk9_12_3 : List Tree := [(.fork 3 3 (.fork 0 3 (.fork 4 3 (.fork 3 2 (.fork 0 2 (.fork 6 3 (.fork 2 3 (.fork 4 2 (.fork 6 2 (.raw 9) (.fork 2 2 (.raw 9) (.fork 3 1 (.raw 9) (.fork 0 1 (.raw 9) (.net 6))))) (.fork 5 3 (.fork 6 2 (.raw 8) (.fork 2 2 (.raw 8) (.net 6))) (.net 8))) (.fork 4 2 (.fork 5 2 (.raw 6) (.fork 3 1 (.raw 9) (.net 5))) (.net 5))) (.fork 2 3 (.fork 4 2 (.fork 5 2 (.raw 10) (.fork 3 1 (.raw 9) (.net 5))) (.net 5)) (.net 6))) (.fork 6 3 (.fork 2 3 (.fork 4 2 (.fork 5 3 (.fork 6 2 (.fork 2 2 (.raw 8) (.net 8)) (.net 8)) (.net 8)) (.net 5)) (.net 5)) (.net 5))) (.fork 5 3 (.fork 4 2 (.fork 5 2 (.fork 6 2 (.fork 2 2 (.fork 4 1 (.fork 0 1 (.fork 6 1 (.fork 2 1 (.fork 5 1 .paid .paid) (.fork 5 1 .paid .paid)) (.fork 2 1 (.fork 5 1 .paid .paid) (.fork 5 1 .paid (.raw 5)))) (.fork 6 1 .paid (.fork 0 2 (.fork 2 1 .paid (.raw 5)) (.raw 5)))) (.fork 0 1 (.fork 6 1 (.fork 5 1 .paid (.fork 2 1 .paid (.raw 5))) (.fork 5 1 .paid (.raw 5))) (.fork 6 1 .paid (.raw 5)))) (.fork 4 1 (.fork 5 1 .paid (.raw 6)) (.raw 6))) (.fork 4 1 (.fork 5 1 .paid .paid) (.net 5))) (.fork 4 1 (.fork 0 1 (.fork 2 1 .paid .paid) .paid) .paid)) (.fork 5 1 .paid .paid)) .paid)) (.fork 6 1 (.net 8) (.fork 2 2 (.net 8) (.net 5)))) (.fork 4 1 (.net 5) (.net 5))) (.fork 4 1 (.fork 5 1 .paid .paid) (.fork 5 1 .paid (.fork 0 1 .paid .paid))))]
theorem chunk9_12_3_ok : Covered (grp batch9 12) [125] :=
  run_ok (grp batch9 12) [125] chunk9_12_3 (by decide +kernel)

private def chunk9_12_4 : List Tree := [(.net 5), (.fork 2 3 (.fork 7 3 (.fork 6 2 (.raw 6) (.fork 2 1 (.raw 10) (.fork 0 3 (.fork 7 2 (.raw 10) (.raw 6)) (.net 4)))) (.fork 0 2 (.raw 11) (.fork 6 2 (.net 11) (.net 4)))) (.fork 0 3 (.net 6) .paid)), (.fork 7 3 (.fork 6 3 (.fork 2 3 (.fork 1 2 (.fork 7 2 (.fork 6 1 (.raw 6) (.fork 2 1 (.raw 10) (.fork 1 1 (.net 6) (.net 4)))) (.net 11)) (.net 4)) (.net 6)) (.net 10)) (.net 11)), (.fork 2 3 (.fork 0 3 (.fork 7 3 (.fork 6 3 (.fork 2 2 (.fork 3 1 (.raw 4) (.fork 5 1 (.net 4) (.fork 5 3 (.net 4) (.net 9)))) (.net 4)) (.net 10)) (.net 11)) (.net 4)) (.net 6)), (.net 4), (.fork 7 3 (.fork 2 3 (.fork 0 3 (.fork 4 2 (.fork 6 3 (.fork 7 1 (.raw 4) (.fork 0 1 (.raw 11) (.fork 4 1 (.net 4) (.fork 7 2 (.net 4) (.net 4))))) (.net 10)) (.net 4)) (.net 4)) (.net 6)) (.net 11)), (.fork 4 1 (.net 4) (.net 4)), (.fork 6 2 (.net 6) (.net 6)), (.net 6)]
theorem chunk9_12_4_ok : Covered (grp batch9 12) [127, 229, 231, 237, 239, 245, 247, 253, 255] :=
  run_ok (grp batch9 12) [127, 229, 231, 237, 239, 245, 247, 253, 255] chunk9_12_4 (by decide +kernel)

private def chunk9_12_5 : List Tree := [(.fork 8 3 (.fork 2 3 (.fork 1 3 (.fork 2 1 (.raw 9) (.fork 5 2 (.raw 6) (.fork 8 2 (.fork 1 2 (.raw 6) (.fork 0 3 (.raw 9) (.fork 2 2 (.raw 9) (.net 6)))) (.fork 1 2 (.fork 2 2 (.raw 12) (.net 12)) (.net 9))))) (.fork 5 3 (.fork 2 1 (.raw 5) (.fork 8 2 (.fork 0 3 (.raw 5) (.raw 6)) (.fork 5 2 (.raw 6) (.net 5)))) (.fork 2 1 (.raw 9) (.fork 0 3 (.net 9) (.net 9))))) (.fork 5 2 (.raw 6) (.fork 8 2 (.fork 1 2 (.raw 6) (.fork 5 3 (.raw 6) (.net 5))) (.net 6)))) (.fork 2 3 (.fork 1 3 (.fork 2 2 (.fork 5 3 (.raw 12) (.fork 1 2 (.raw 12) (.net 9))) (.fork 0 3 (.net 12) (.net 6))) (.net 12)) (.net 6)))]
theorem chunk9_12_5_ok : Covered (grp batch9 12) [295] :=
  run_ok (grp batch9 12) [295] chunk9_12_5 (by decide +kernel)

private def chunk9_12_6 : List Tree := [(.fork 3 3 (.fork 8 3 (.fork 2 3 (.fork 3 2 (.fork 5 3 (.fork 1 3 (.fork 8 2 (.fork 0 2 (.raw 9) (.fork 5 1 (.raw 4) (.fork 2 2 (.fork 3 1 (.raw 4) (.fork 5 2 (.raw 4) (.net 4))) (.fork 3 1 (.net 4) (.net 4))))) (.fork 2 2 (.fork 5 1 (.raw 4) (.fork 0 2 (.raw 9) (.fork 2 1 (.net 4) (.net 4)))) (.net 6))) (.fork 5 2 (.fork 8 2 (.fork 0 2 (.raw 5) (.net 4)) (.net 4)) (.net 4))) (.fork 0 1 (.net 9) (.fork 1 3 (.fork 8 2 (.fork 0 2 (.raw 9) (.fork 3 1 (.net 9) .paid)) (.net 9)) .paid))) (.fork 0 3 (.fork 5 2 (.fork 8 2 (.fork 2 2 (.fork 0 2 (.fork 1 2 (.fork 2 1 (.fork 5 1 (.fork 1 1 (.fork 0 1 .paid .paid) (.fork 0 1 .paid .paid)) (.fork 1 1 (.fork 0 1 .paid .paid) (.fork 0 1 (.fork 8 1 .paid (.raw 4)) (.raw 4)))) (.fork 5 1 (.fork 1 1 (.fork 0 1 .paid (.fork 8 1 .paid (.raw 4))) (.fork 0 1 .paid (.raw 4))) (.fork 1 1 (.fork 0 1 .paid (.raw 4)) (.raw 4)))) (.fork 5 1 (.fork 0 1 .paid (.raw 5)) (.raw 5))) (.fork 2 1 (.fork 1 1 .paid (.raw 5)) (.raw 5))) (.fork 0 1 .paid .paid)) (.fork 0 1 .paid .paid)) (.fork 0 1 .paid .paid)) .paid)) (.fork 1 1 (.net 6) (.net 6))) (.fork 2 1 (.net 12) (.net 12))) (.fork 2 1 (.fork 5 1 .paid .paid) (.fork 5 1 .paid .paid)))]
theorem chunk9_12_6_ok : Covered (grp batch9 12) [303] :=
  run_ok (grp batch9 12) [303] chunk9_12_6 (by decide +kernel)


end Erdos151.Order67.Master.Price125
