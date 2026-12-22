import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_15_8 : List Tree := [(.fork 0 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 1 3 (.fork 2 3 (.fork 7 3 (.fork 5 3 (.fork 6 3 (.fork 1 2 (.fork 2 2 (.fork 6 2 (.fork 7 2 (.fork 5 2 (.fork 0 3 (.fork 4 3 (.fork 1 1 (.fork 4 2 (.fork 5 1 (.raw 4) (.fork 0 2 (.raw 6) (.fork 2 1 (.net 4) .paid))) (.fork 2 1 (.fork 6 1 (.raw 4) (.net 4)) (.net 4))) (.fork 4 2 (.fork 2 1 (.fork 0 2 (.raw 5) (.fork 5 1 (.net 4) (.net 4))) (.net 4)) (.net 4))) (.fork 1 1 (.net 8) .paid)) (.fork 5 1 (.net 4) (.net 4))) (.fork 1 1 (.net 4) .paid)) (.fork 2 1 (.net 4) .paid)) (.fork 5 1 (.net 4) (.net 5))) (.net 6)) (.net 4)) (.net 10)) (.net 9)) (.net 11)) .paid) .paid))), (.raw 1), (.raw 1)]
theorem chunk0_15_8_ok : Covered (grp batch0 15) [247, 248, 249] :=
  run_ok (grp batch0 15) [247, 248, 249] chunk0_15_8 (by decide +kernel)

private def chunk0_15_9 : List Tree := [(.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 4 2 (.fork 1 2 (.fork 7 3 (.fork 6 3 (.fork 5 3 (.fork 3 3 (.fork 7 2 (.fork 6 2 (.fork 5 2 (.raw 5) (.net 5)) (.net 5)) (.net 5)) (.net 7)) (.net 9)) (.net 10)) (.net 11)) (.net 5)) (.net 5))))))]
theorem chunk0_15_9_ok : Covered (grp batch0 15) [250] :=
  run_ok (grp batch0 15) [250] chunk0_15_9 (by decide +kernel)

private def chunk0_15_10 : List Tree := [(.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 5 3 (.fork 4 3 (.fork 3 3 (.fork 1 3 (.fork 0 3 (.fork 5 2 (.fork 4 2 (.fork 3 2 (.fork 1 2 (.fork 0 2 (.fork 7 3 (.fork 6 3 (.fork 7 2 (.fork 6 2 (.fork 5 1 (.raw 5) (.fork 1 1 (.raw 7) (.fork 4 1 (.raw 5) (.net 5)))) (.fork 3 1 (.fork 1 1 (.raw 8) (.net 4)) (.fork 4 1 (.net 4) (.net 4)))) (.fork 6 2 (.fork 5 1 (.fork 4 1 (.raw 5) (.net 4)) (.fork 1 1 (.net 4) (.net 4))) (.net 4))) (.fork 3 1 (.net 10) (.net 10))) (.fork 5 1 (.net 11) (.net 11))) (.fork 5 1 (.net 4) (.net 4))) (.fork 5 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.fork 3 1 (.net 4) (.net 4))) (.fork 1 1 (.net 4) (.net 4))) (.net 4)) (.net 5)) (.net 7)) (.net 8)) (.net 9)))), (.raw 1), (.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 6 2 (.fork 5 2 (.fork 4 2 (.fork 7 1 (.net 4) (.fork 2 1 (.net 7) (.net 4))) (.net 4)) (.net 4)) (.net 4)))))]
theorem chunk0_15_10_ok : Covered (grp batch0 15) [251, 252, 253] :=
  run_ok (grp batch0 15) [251, 252, 253] chunk0_15_10 (by decide +kernel)

private def chunk0_15_11 : List Tree := [(.fork 5 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 7 3 (.fork 6 3 (.fork 4 3 (.fork 1 3 (.fork 2 3 (.fork 7 2 (.fork 6 2 (.fork 4 2 (.fork 1 2 (.fork 2 2 (.fork 5 3 (.fork 3 3 (.fork 5 2 (.fork 3 2 (.fork 7 1 (.raw 5) (.fork 4 1 (.raw 5) (.fork 1 1 (.raw 8) (.net 5)))) (.fork 6 1 (.fork 4 1 (.raw 5) (.net 5)) (.fork 1 1 (.net 5) (.net 5)))) (.fork 3 2 (.fork 7 1 (.fork 1 1 (.raw 8) (.net 5)) (.fork 4 1 (.net 5) (.net 5))) (.net 5))) (.fork 6 1 (.net 7) (.net 7))) (.fork 7 1 (.net 9) (.net 9))) (.fork 7 1 (.net 6) (.net 6))) (.fork 6 1 (.net 5) (.net 5))) (.fork 7 1 (.net 5) (.net 5))) (.fork 1 1 (.net 5) (.net 5))) (.fork 4 1 (.net 5) (.net 5))) (.net 6)) (.net 5)) (.net 8)) (.net 10)) (.net 11))))]
theorem chunk0_15_11_ok : Covered (grp batch0 15) [254] :=
  run_ok (grp batch0 15) [254] chunk0_15_11 (by decide +kernel)

private def chunk0_15_12 : List Tree := [(.fork 7 3 (.fork 6 3 (.fork 5 3 (.fork 4 3 (.fork 3 3 (.fork 1 3 (.fork 2 3 (.fork 0 3 (.fork 7 2 (.fork 6 2 (.fork 5 2 (.fork 4 2 (.fork 3 2 (.fork 1 2 (.fork 2 2 (.fork 0 2 (.fork 7 1 (.fork 5 1 (.fork 4 1 (.raw 4) (.fork 1 1 (.raw 4) (.fork 2 1 (.raw 5) (.net 5)))) (.fork 4 1 (.fork 1 1 (.raw 6) (.fork 3 1 (.raw 4) (.net 5))) (.fork 1 1 (.fork 6 1 (.raw 6) (.net 8)) (.fork 6 1 (.net 4) (.net 8))))) (.fork 5 1 (.fork 4 1 (.fork 1 1 (.raw 4) (.fork 6 1 (.raw 5) (.net 4))) (.fork 1 1 (.fork 6 1 (.raw 4) (.net 7)) (.fork 6 1 (.net 4) (.net 5)))) (.fork 4 1 (.fork 1 1 (.fork 6 1 (.raw 6) (.net 4)) (.fork 6 1 (.net 4) (.net 5))) (.fork 1 1 (.fork 3 1 (.net 4) (.net 7)) (.net 5))))) (.fork 5 1 (.fork 3 1 (.fork 7 1 (.raw 4) (.net 4)) (.net 4)) (.fork 7 1 (.net 4) (.net 4)))) (.fork 7 1 (.fork 6 1 (.fork 5 1 (.net 6) (.net 6)) (.net 6)) (.fork 5 1 (.net 6) (.net 6)))) (.fork 6 1 (.fork 5 1 (.net 4) (.net 4)) (.net 5))) (.fork 6 1 (.fork 4 1 (.net 7) (.net 4)) (.net 7))) (.fork 7 1 (.fork 3 1 (.net 4) (.net 4)) (.net 6))) (.fork 7 1 (.fork 1 1 (.net 9) (.net 4)) (.net 9))) (.fork 3 1 (.fork 1 1 (.net 10) (.net 4)) (.net 10))) (.fork 5 1 (.fork 4 1 (.net 11) (.net 4)) (.net 11))) (.fork 5 1 (.net 4) (.net 4))) (.fork 7 1 (.net 6) (.net 6))) (.net 5)) (.net 7)) (.net 8)) (.net 9)) (.net 10)) (.net 11))]
theorem chunk0_15_12_ok : Covered (grp batch0 15) [255] :=
  run_ok (grp batch0 15) [255] chunk0_15_12 (by decide +kernel)

private def chunk0_16_0 : List Tree := [(.fork 6 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 1 3 (.fork 5 3 (.fork 1 2 (.fork 6 3 (.fork 4 3 (.fork 3 3 (.fork 5 1 (.fork 6 2 (.raw 7) (.raw 1)) (.fork 6 2 (.fork 4 2 (.raw 5) (.fork 3 2 (.raw 5) (.fork 1 1 (.raw 7) (.net 7)))) (.fork 4 2 (.fork 3 2 (.raw 5) (.fork 1 1 (.raw 7) (.net 7))) (.fork 1 1 (.net 7) (.net 8))))) (.fork 5 1 .paid (.raw 1))) (.fork 1 1 (.net 8) (.net 8))) (.fork 1 1 (.net 10) (.net 10))) (.fork 5 1 .paid (.fork 6 2 (.fork 4 2 (.net 5) (.net 5)) (.net 5)))) (.raw 1)) (.net 5)))))]
theorem chunk0_16_0_ok : Covered (grp batch0 16) [113, 115, 120, 121, 122] :=
  run_ok (grp batch0 16) [113, 115, 120, 121, 122] chunk0_16_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
