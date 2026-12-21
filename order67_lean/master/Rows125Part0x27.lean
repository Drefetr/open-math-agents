import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_20_4 : List Tree := [(.fork 0 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 7 2 (.fork 1 2 (.fork 0 2 (.fork 3 1 (.fork 4 1 (.net 6) (.net 5)) (.net 7)) (.net 4)) (.net 4)) (.net 4))))), (.raw 1), (.raw 1), (.raw 1), (.fork 3 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 7 2 (.fork 1 2 (.fork 3 2 (.fork 0 1 (.fork 5 1 (.net 6) (.net 5)) (.net 4)) (.net 7)) (.net 4)) (.net 4))))), (.raw 1), (.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 1 2 (.fork 6 3 (.fork 7 3 (.fork 5 3 (.fork 4 3 (.fork 7 2 (.fork 6 2 (.fork 5 2 (.raw 5) (.fork 4 2 (.raw 5) (.net 8))) (.raw 1)) (.raw 1)) (.net 8)) (.net 9)) (.raw 1)) (.raw 1)) (.raw 1))))))]
theorem chunk0_20_4_ok : Covered (grp batch0 20) [223, 234, 235, 238, 239, 240, 241, 242] :=
  run_ok (grp batch0 20) [223, 234, 235, 238, 239, 240, 241, 242] chunk0_20_4 (by decide +kernel)

private def chunk0_20_5 : List Tree := [(.fork 6 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 2 (.fork 4 2 (.fork 6 2 (.fork 0 2 (.net 5) (.fork 1 1 (.net 4) (.net 4))) (.fork 5 1 (.net 10) (.net 10))) (.net 4)) (.net 4)))))), (.raw 1), (.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 3 (.fork 1 3 (.fork 6 3 (.fork 2 3 (.fork 7 2 (.fork 1 2 (.fork 6 2 (.fork 2 2 (.fork 5 3 (.fork 4 3 (.fork 5 2 (.fork 4 2 (.fork 7 1 (.raw 6) (.fork 2 1 (.raw 5) (.raw 1))) (.fork 7 1 (.fork 1 1 (.raw 6) (.fork 6 1 (.raw 5) (.raw 1))) (.fork 2 1 (.fork 6 1 (.raw 5) (.raw 1)) (.raw 1)))) (.fork 4 2 (.fork 7 1 (.fork 1 1 (.raw 6) (.fork 6 1 (.raw 5) (.raw 1))) (.fork 2 1 (.fork 6 1 (.raw 5) (.raw 1)) (.raw 1))) (.fork 7 1 (.net 5) (.net 8)))) (.fork 7 1 (.net 8) (.net 8))) (.fork 7 1 (.net 9) (.net 9))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))]
theorem chunk0_20_5_ok : Covered (grp batch0 20) [243, 244, 245, 246] :=
  run_ok (grp batch0 20) [243, 244, 245, 246] chunk0_20_5 (by decide +kernel)

private def chunk0_20_6 : List Tree := [(.fork 0 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 2 (.fork 5 2 (.fork 1 2 (.fork 0 3 (.fork 6 2 (.fork 2 2 (.fork 4 3 (.fork 4 2 (.fork 0 2 (.fork 5 1 (.fork 7 1 (.raw 6) (.fork 1 1 (.raw 10) (.net 5))) (.fork 7 1 (.fork 1 1 (.raw 6) (.net 5)) (.net 5))) (.fork 7 1 (.fork 1 1 (.fork 5 1 (.net 4) (.fork 2 1 (.fork 6 1 .paid .paid) .paid)) (.net 4)) (.net 4))) (.fork 0 2 (.fork 5 1 (.fork 6 1 (.net 6) (.net 4)) (.net 5)) (.net 4))) (.net 8)) (.net 6)) (.net 10)) (.net 4)) (.net 4)) (.net 9)) (.net 4)))), (.raw 1), (.raw 1), (.fork 6 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 7 2 (.fork 5 2 (.fork 6 2 (.fork 3 2 (.net 5) (.fork 1 1 (.net 7) (.net 7))) (.fork 4 1 (.net 10) (.net 10))) (.net 5)) (.net 5))))))]
theorem chunk0_20_6_ok : Covered (grp batch0 20) [247, 248, 249, 250] :=
  run_ok (grp batch0 20) [247, 248, 249, 250] chunk0_20_6 (by decide +kernel)

private def chunk0_20_7 : List Tree := [(.fork 6 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 5 2 (.fork 4 2 (.fork 1 2 (.fork 6 3 (.fork 3 2 (.fork 0 2 (.fork 7 3 (.fork 7 2 (.fork 6 2 (.fork 1 1 (.fork 5 1 (.raw 4) (.fork 4 1 (.raw 7) (.net 8))) (.fork 5 1 (.fork 4 1 (.raw 4) (.net 4)) (.net 4))) (.fork 5 1 (.fork 4 1 (.fork 1 1 (.net 10) (.fork 0 1 (.fork 3 1 .paid .paid) .paid)) (.net 10)) (.net 10))) (.fork 6 2 (.fork 1 1 (.fork 3 1 (.net 4) (.net 4)) (.net 4)) (.net 10))) (.net 11)) (.net 4)) (.net 7)) (.net 10)) (.net 5)) (.net 4)) (.net 4)))), (.raw 1), (.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 5 2 (.fork 4 2 (.fork 6 2 (.fork 2 1 (.fork 7 1 (.net 4) (.net 4)) (.net 6)) (.net 10)) (.net 4)) (.net 4)))))]
theorem chunk0_20_7_ok : Covered (grp batch0 20) [251, 252, 253] :=
  run_ok (grp batch0 20) [251, 252, 253] chunk0_20_7 (by decide +kernel)

private def chunk0_20_8 : List Tree := [(.fork 3 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 7 2 (.fork 4 2 (.fork 1 2 (.fork 3 3 (.fork 6 2 (.fork 2 2 (.fork 5 3 (.fork 5 2 (.fork 3 2 (.fork 4 1 (.fork 7 1 (.raw 6) (.fork 1 1 (.raw 10) (.net 5))) (.fork 7 1 (.fork 1 1 (.raw 6) (.net 5)) (.net 5))) (.fork 7 1 (.fork 1 1 (.fork 4 1 (.net 7) (.fork 2 1 (.fork 6 1 .paid .paid) .paid)) (.net 7)) (.net 7))) (.fork 3 2 (.fork 4 1 (.fork 6 1 (.net 6) (.net 5)) (.net 5)) (.net 7))) (.net 9)) (.net 6)) (.net 10)) (.net 7)) (.net 5)) (.net 8)) (.net 5))))]
theorem chunk0_20_8_ok : Covered (grp batch0 20) [254] :=
  run_ok (grp batch0 20) [254] chunk0_20_8 (by decide +kernel)

private def chunk0_20_9 : List Tree := [(.fork 6 3 (.fork 3 3 (.fork 2 3 (.fork 0 3 (.fork 7 2 (.fork 5 2 (.fork 4 2 (.fork 1 2 (.fork 6 2 (.fork 3 2 (.fork 2 2 (.fork 0 2 (.fork 7 1 (.fork 5 1 (.fork 4 1 (.fork 3 1 (.raw 6) (.fork 0 1 (.raw 6) (.fork 2 1 (.raw 4) (.net 4)))) (.fork 1 1 (.fork 6 1 (.raw 4) (.net 4)) (.net 5))) (.fork 4 1 (.fork 1 1 (.fork 6 1 (.raw 7) (.net 4)) (.net 4)) (.fork 1 1 (.net 5) (.net 5)))) (.fork 5 1 (.fork 4 1 (.fork 1 1 (.fork 6 1 (.raw 4) (.net 10)) (.net 4)) (.fork 1 1 (.net 6) (.net 5))) (.fork 4 1 (.fork 1 1 (.net 4) (.net 5)) (.net 8)))) (.fork 5 1 (.net 4) (.net 4))) (.fork 7 1 (.net 6) (.net 6))) (.fork 4 1 (.net 7) (.net 7))) (.fork 1 1 (.net 10) (.net 10))) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 4)) (.net 6)) (.net 7)) (.net 10))]
theorem chunk0_20_9_ok : Covered (grp batch0 20) [255] :=
  run_ok (grp batch0 20) [255] chunk0_20_9 (by decide +kernel)


end Erdos151.Order67.Master.Price125
