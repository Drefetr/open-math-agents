import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk9_12_7 : List Tree := [(.fork 4 3 (.fork 5 3 (.fork 8 3 (.fork 4 1 (.raw 5) (.fork 1 2 (.raw 8) (.fork 5 2 (.fork 0 3 (.raw 5) (.raw 8)) (.fork 8 2 (.raw 8) (.net 5))))) (.fork 4 1 (.raw 12) (.fork 5 2 (.fork 0 3 (.raw 12) (.fork 1 3 (.raw 8) (.net 5))) (.fork 1 2 (.raw 8) (.net 5))))) (.fork 8 3 (.fork 4 2 (.raw 9) (.fork 0 3 (.raw 9) (.net 8))) (.net 9))) (.fork 5 3 (.fork 8 2 (.raw 8) (.fork 1 2 (.raw 8) (.fork 8 3 (.net 8) (.net 8)))) (.net 8))), (.fork 8 3 (.fork 4 3 (.fork 2 3 (.fork 5 3 (.fork 1 3 (.fork 8 2 (.fork 0 2 (.raw 9) (.fork 4 1 (.raw 6) (.net 4))) (.net 4)) (.net 5)) (.net 4)) (.net 6)) (.net 8)) (.net 12))]
theorem chunk9_12_7_ok : Covered (grp batch9 12) [307, 311] :=
  run_ok (grp batch9 12) [307, 311] chunk9_12_7 (by decide +kernel)

private def chunk9_12_8 : List Tree := [(.fork 3 3 (.fork 5 3 (.fork 4 3 (.fork 3 2 (.fork 5 2 (.fork 8 3 (.fork 1 3 (.fork 4 2 (.fork 8 2 (.raw 4) (.fork 1 2 (.raw 4) (.fork 3 1 (.raw 4) (.fork 5 1 (.raw 4) (.net 5))))) (.fork 0 3 (.fork 8 2 (.raw 8) (.fork 1 2 (.raw 8) (.net 5))) (.net 4))) (.fork 4 2 (.fork 0 2 (.raw 5) (.fork 3 1 (.raw 4) (.net 4))) (.net 4))) (.fork 1 3 (.fork 4 2 (.fork 0 2 (.raw 12) (.fork 3 1 (.raw 4) (.net 4))) (.net 4)) (.net 5))) (.fork 8 3 (.fork 1 3 (.fork 4 2 (.fork 0 3 (.fork 8 2 (.fork 1 2 (.raw 4) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 4))) (.fork 0 3 (.fork 4 2 (.fork 0 2 (.fork 8 2 (.fork 1 2 (.fork 4 1 (.fork 5 1 (.fork 8 1 (.fork 1 1 (.fork 0 1 .paid .paid) (.fork 0 1 .paid .paid)) (.fork 1 1 (.fork 0 1 .paid .paid) (.fork 0 1 .paid (.raw 4)))) (.fork 8 1 .paid (.fork 0 1 .paid (.raw 4)))) (.fork 5 1 (.fork 8 1 (.fork 0 1 .paid (.fork 1 1 .paid (.raw 4))) (.fork 0 1 .paid (.raw 4))) (.fork 8 1 .paid (.raw 4)))) (.fork 4 1 (.fork 0 1 .paid (.raw 5)) (.raw 5))) (.fork 4 1 (.fork 0 1 .paid .paid) (.net 4))) (.fork 4 1 (.fork 1 1 .paid .paid) .paid)) (.fork 0 1 .paid .paid)) .paid)) (.fork 8 1 (.net 8) (.fork 1 2 (.net 8) (.net 4)))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.fork 0 1 .paid .paid) (.fork 0 1 .paid (.fork 0 2 (.fork 1 1 .paid .paid) .paid))))]
theorem chunk9_12_8_ok : Covered (grp batch9 12) [315] :=
  run_ok (grp batch9 12) [315] chunk9_12_8 (by decide +kernel)

private def chunk9_12_9 : List Tree := [(.net 4)]
theorem chunk9_12_9_ok : Covered (grp batch9 12) [319] :=
  run_ok (grp batch9 12) [319] chunk9_12_9 (by decide +kernel)

private def chunk9_12_10 : List Tree := [(.fork 8 3 (.fork 6 3 (.fork 2 3 (.fork 1 3 (.fork 8 2 (.fork 6 2 (.fork 2 2 (.fork 1 1 (.raw 4) (.fork 5 2 (.raw 4) (.fork 0 2 (.raw 5) (.fork 1 2 (.fork 2 1 (.raw 9) (.fork 8 1 (.raw 4) (.net 4))) (.fork 2 1 (.net 4) (.net 4)))))) (.fork 0 3 (.fork 1 1 (.raw 6) (.fork 5 2 (.raw 6) (.fork 0 1 (.net 9) (.fork 6 1 (.net 4) (.net 5))))) (.fork 1 1 (.net 4) (.net 4)))) (.fork 1 2 (.fork 0 3 (.fork 2 1 (.raw 9) (.fork 5 2 (.raw 6) (.net 9))) (.net 4)) (.net 5))) (.fork 2 2 (.fork 5 3 (.fork 1 1 (.net 4) (.fork 0 2 (.net 5) (.net 4))) (.net 9)) (.net 6))) (.fork 2 1 (.net 5) (.fork 0 2 (.net 5) (.net 4)))) (.fork 1 1 (.net 6) (.fork 5 2 (.net 6) (.net 4)))) (.fork 0 2 (.fork 5 2 (.fork 1 1 (.fork 8 1 (.fork 2 1 (.fork 5 1 .paid (.fork 0 1 .paid (.raw 4))) (.fork 0 1 .paid (.raw 6))) .paid) (.fork 2 1 (.fork 0 1 .paid .paid) (.net 4))) (.net 4)) (.net 4))) (.fork 5 2 (.fork 0 2 (.fork 2 1 (.fork 6 1 (.fork 1 1 (.fork 0 1 .paid (.fork 5 1 .paid (.raw 4))) (.fork 5 1 .paid (.raw 5))) .paid) (.fork 1 1 (.fork 5 1 .paid .paid) (.net 4))) (.net 4)) (.net 4)))]
theorem chunk9_12_10_ok : Covered (grp batch9 12) [359] :=
  run_ok (grp batch9 12) [359] chunk9_12_10 (by decide +kernel)

private def chunk9_12_11 : List Tree := [(.fork 2 3 (.fork 1 3 (.fork 5 3 (.fork 0 3 (.fork 8 2 (.fork 6 2 (.fork 3 2 (.fork 2 2 (.fork 1 1 (.raw 4) (.fork 5 1 (.raw 4) (.fork 0 1 (.raw 5) (.fork 1 2 (.fork 2 1 (.raw 9) (.fork 8 1 (.raw 4) (.net 4))) (.net 4))))) (.fork 3 1 (.net 9) (.net 4))) (.fork 2 1 (.fork 0 1 .paid .paid) (.fork 0 1 .paid .paid))) (.net 4)) (.net 4)) (.net 4)) (.net 9)) (.net 5)) (.net 6))]
theorem chunk9_12_11_ok : Covered (grp batch9 12) [367] :=
  run_ok (grp batch9 12) [367] chunk9_12_11 (by decide +kernel)

private def chunk9_12_12 : List Tree := [(.fork 6 3 (.fork 8 3 (.fork 4 3 (.fork 1 3 (.fork 5 3 (.fork 6 2 (.fork 8 2 (.fork 4 1 (.raw 5) (.fork 1 1 (.raw 4) (.fork 0 2 (.raw 5) (.fork 5 1 (.raw 4) (.fork 4 2 (.fork 5 2 (.raw 4) (.net 9)) (.net 8)))))) (.fork 5 2 (.fork 1 1 (.raw 4) (.fork 0 2 (.raw 5) (.fork 6 1 (.net 4) (.net 4)))) (.net 9))) (.fork 8 2 (.fork 1 2 (.fork 0 2 (.raw 9) (.net 4)) (.net 5)) (.net 12))) (.fork 6 2 (.fork 8 2 (.fork 0 2 (.raw 9) (.net 9)) (.net 9)) (.net 4))) (.fork 4 1 (.net 5) (.net 5))) (.fork 8 1 (.net 8) (.net 8))) (.fork 4 1 (.net 12) (.net 12))) (.fork 5 2 (.fork 0 2 (.fork 8 1 (.fork 1 1 (.fork 0 1 .paid (.fork 4 1 .paid (.raw 8))) (.fork 0 1 .paid (.net 4))) (.fork 1 1 (.fork 0 1 .paid (.net 4)) (.net 4))) (.net 4)) .paid))]
theorem chunk9_12_12_ok : Covered (grp batch9 12) [371] :=
  run_ok (grp batch9 12) [371] chunk9_12_12 (by decide +kernel)


end Erdos151.Order67.Master.Price125
