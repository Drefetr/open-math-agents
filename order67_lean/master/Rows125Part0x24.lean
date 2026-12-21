import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_16_1 : List Tree := [(.fork 6 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 1 3 (.fork 0 3 (.fork 3 3 (.fork 5 3 (.fork 1 2 (.fork 0 2 (.fork 5 2 (.fork 3 2 (.fork 6 3 (.fork 4 3 (.fork 1 1 (.fork 6 2 (.raw 4) (.fork 3 1 (.raw 4) (.fork 0 1 (.raw 7) (.net 4)))) (.fork 6 2 (.fork 4 2 (.raw 5) (.fork 0 1 (.raw 5) (.net 4))) (.fork 4 2 (.fork 0 1 (.raw 5) (.net 4)) (.net 5)))) (.fork 1 1 (.fork 3 1 (.raw 8) (.net 8)) (.net 8))) (.fork 1 1 (.fork 3 1 (.net 10) (.net 10)) (.net 10))) (.fork 0 1 (.fork 1 1 (.net 7) (.net 5)) (.raw 1))) (.fork 6 2 (.fork 4 2 (.fork 1 1 (.net 9) (.raw 1)) (.net 4)) (.net 4))) (.fork 3 1 (.net 4) (.raw 1))) (.fork 5 1 (.net 5) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))]
theorem chunk0_16_1_ok : Covered (grp batch0 16) [123, 142, 158, 202, 206] :=
  run_ok (grp batch0 16) [123, 142, 158, 202, 206] chunk0_16_1 (by decide +kernel)

private def chunk0_16_2 : List Tree := [(.fork 3 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 4 3 (.fork 7 3 (.fork 4 2 (.fork 6 3 (.fork 3 3 (.fork 1 3 (.fork 7 1 (.fork 6 2 (.raw 5) (.net 4)) (.fork 6 2 (.fork 3 2 (.raw 5) (.fork 1 2 (.raw 7) (.fork 4 1 (.raw 5) (.net 5)))) (.fork 7 2 (.fork 3 2 (.raw 5) (.net 7)) (.raw 1)))) (.fork 4 1 (.net 5) (.net 5))) (.fork 4 1 (.net 7) (.net 7))) (.fork 7 1 .paid (.raw 1))) (.fork 7 1 .paid (.fork 6 2 (.fork 3 2 (.net 8) (.net 7)) (.net 8)))) (.raw 1)) (.net 8)))))]
theorem chunk0_16_2_ok : Covered (grp batch0 16) [218] :=
  run_ok (grp batch0 16) [218] chunk0_16_2 (by decide +kernel)

private def chunk0_16_3 : List Tree := [(.fork 3 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 4 3 (.fork 2 3 (.fork 6 3 (.fork 7 3 (.fork 4 2 (.fork 2 2 (.fork 7 2 (.fork 6 2 (.fork 3 3 (.fork 1 3 (.fork 4 1 (.fork 3 2 (.raw 5) (.fork 6 1 (.raw 5) (.fork 2 1 (.raw 5) (.net 6)))) (.fork 3 2 (.fork 1 2 (.raw 8) (.fork 2 1 (.raw 8) (.net 5))) (.fork 1 2 (.fork 2 1 (.raw 8) (.net 6)) (.net 5)))) (.fork 4 1 (.fork 6 1 (.raw 5) (.net 5)) (.net 5))) (.fork 4 1 (.fork 6 1 (.net 7) (.net 7)) (.net 7))) (.fork 2 1 (.fork 4 1 (.net 10) (.net 5)) (.raw 1))) (.fork 3 2 (.fork 1 2 (.fork 4 1 (.net 11) (.raw 1)) (.net 5)) (.net 5))) (.fork 6 1 (.net 6) (.raw 1))) (.fork 7 1 (.net 8) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))]
theorem chunk0_16_3_ok : Covered (grp batch0 16) [222] :=
  run_ok (grp batch0 16) [222] chunk0_16_3 (by decide +kernel)

private def chunk0_17_0 : List Tree := [(.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 4 3 (.fork 3 3 (.fork 4 2 (.fork 7 3 (.fork 5 3 (.fork 1 3 (.fork 3 1 (.fork 7 2 (.raw 5) (.raw 1)) (.fork 7 2 (.fork 5 2 (.raw 5) (.fork 3 2 (.raw 5) (.raw 1))) (.fork 5 2 (.fork 1 2 (.raw 8) (.fork 4 1 (.raw 5) (.net 5))) (.fork 4 1 (.net 9) (.net 9))))) (.fork 4 1 (.net 5) (.net 5))) (.fork 3 1 .paid (.raw 1))) (.fork 4 1 (.net 11) (.net 11))) (.fork 3 1 .paid (.fork 7 2 (.fork 5 2 (.net 8) (.net 8)) (.net 8)))) (.raw 1)) (.net 8)))))]
theorem chunk0_17_0_ok : Covered (grp batch0 17) [116, 118, 139, 155, 170, 171, 186] :=
  run_ok (grp batch0 17) [116, 118, 139, 155, 170, 171, 186] chunk0_17_0 (by decide +kernel)

private def chunk0_17_1 : List Tree := [(.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 4 3 (.fork 0 3 (.fork 5 3 (.fork 3 3 (.fork 4 2 (.fork 0 2 (.fork 3 2 (.fork 5 2 (.fork 7 3 (.fork 1 3 (.fork 4 1 (.fork 7 2 (.raw 4) (.fork 5 1 (.raw 4) (.fork 0 1 (.raw 5) (.net 4)))) (.fork 7 2 (.fork 1 2 (.raw 8) (.fork 0 1 (.raw 8) (.net 4))) (.fork 1 2 (.fork 0 1 (.raw 8) (.net 4)) (.net 5)))) (.fork 4 1 (.fork 5 1 (.raw 5) (.net 5)) (.net 5))) (.fork 4 1 (.fork 5 1 (.net 11) (.net 11)) (.net 11))) (.fork 0 1 (.fork 4 1 (.net 9) (.net 5)) (.raw 1))) (.fork 7 2 (.fork 1 2 (.fork 4 1 (.net 7) (.raw 1)) (.net 4)) (.net 4))) (.fork 5 1 (.net 4) (.raw 1))) (.fork 3 1 (.net 8) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))]
theorem chunk0_17_1_ok : Covered (grp batch0 17) [187, 240] :=
  run_ok (grp batch0 17) [187, 240] chunk0_17_1 (by decide +kernel)

private def chunk0_17_2 : List Tree := [(.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 1 3 (.fork 6 3 (.fork 1 2 (.fork 7 3 (.fork 5 3 (.fork 4 3 (.fork 6 1 (.fork 7 2 (.raw 8) (.net 4)) (.fork 7 2 (.fork 5 2 (.raw 5) (.fork 4 2 (.raw 5) (.fork 1 1 (.raw 8) (.net 8)))) (.fork 6 2 (.fork 5 2 (.raw 8) (.net 9)) (.raw 1)))) (.fork 1 1 (.net 8) (.net 8))) (.fork 1 1 (.net 9) (.net 9))) (.fork 6 1 .paid (.raw 1))) (.fork 6 1 .paid (.fork 7 2 (.fork 5 2 (.net 5) (.net 5)) (.net 5)))) (.raw 1)) (.net 5)))))]
theorem chunk0_17_2_ok : Covered (grp batch0 17) [242, 244] :=
  run_ok (grp batch0 17) [242, 244] chunk0_17_2 (by decide +kernel)

private def chunk0_17_3 : List Tree := [(.fork 5 1 (.raw 1) (.fork 4 1 (.raw 1) (.fork 1 3 (.fork 2 3 (.fork 7 3 (.fork 6 3 (.fork 1 2 (.fork 2 2 (.fork 6 2 (.fork 7 2 (.fork 5 3 (.fork 4 3 (.fork 1 1 (.fork 5 2 (.raw 6) (.fork 7 1 (.raw 6) (.fork 2 1 (.raw 8) (.net 6)))) (.fork 5 2 (.fork 4 2 (.raw 5) (.fork 2 1 (.raw 5) (.net 5))) (.fork 4 2 (.fork 2 1 (.raw 5) (.net 5)) (.net 5)))) (.fork 1 1 (.fork 7 1 (.raw 8) (.net 8)) (.net 8))) (.fork 1 1 (.fork 7 1 (.net 9) (.net 9)) (.net 9))) (.fork 2 1 (.fork 1 1 (.net 11) (.net 5)) (.raw 1))) (.fork 5 2 (.fork 4 2 (.fork 1 1 (.net 10) (.raw 1)) (.net 5)) (.net 5))) (.fork 7 1 (.net 6) (.raw 1))) (.fork 6 1 (.net 5) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))]
theorem chunk0_17_3_ok : Covered (grp batch0 17) [246] :=
  run_ok (grp batch0 17) [246] chunk0_17_3 (by decide +kernel)

private def chunk0_18_0 : List Tree := [(.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 3 1 (.raw 1) (.fork 7 2 (.fork 6 2 (.fork 5 2 (.fork 3 2 (.net 4) (.net 4)) (.net 4)) (.net 4)) (.net 4))))))]
theorem chunk0_18_0_ok : Covered (grp batch0 18) [232, 233, 236, 237] :=
  run_ok (grp batch0 18) [232, 233, 236, 237] chunk0_18_0 (by decide +kernel)


end Erdos151.Order67.Master.Price125
