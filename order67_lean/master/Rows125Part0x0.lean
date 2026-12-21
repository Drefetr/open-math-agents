import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_0_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.fork 0 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 2 (.fork 6 3 (.fork 4 3 (.fork 3 3 (.fork 6 2 (.fork 0 3 (.fork 4 2 (.fork 3 2 (.fork 2 3 (.fork 1 3 (.fork 5 1 (.fork 0 2 (.fork 4 1 (.raw 5) (.fork 2 2 (.raw 5) (.net 6))) (.fork 6 1 (.net 4) (.net 7))) (.fork 0 2 (.fork 2 2 (.fork 1 2 (.raw 9) (.net 4)) (.net 4)) (.net 4))) (.fork 6 1 (.net 5) (.net 5))) (.fork 6 1 (.net 6) (.net 6))) (.fork 4 1 (.net 7) (.net 7))) (.fork 3 1 (.net 8) (.net 8))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.net 7)) (.net 8)) (.net 10)) (.net 4))))), (.raw 1), (.raw 1)]
theorem chunk0_0_0_ok : Covered (grp batch0 0) [39, 47, 55, 63, 103, 111, 119, 127, 167, 175, 183] :=
  run_ok (grp batch0 0) [39, 47, 55, 63, 103, 111, 119, 127, 167, 175, 183] chunk0_0_0 (by decide +kernel)

private def chunk0_0_1 : List Tree := [(.fork 0 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 2 (.fork 7 3 (.fork 4 3 (.fork 3 3 (.fork 7 2 (.fork 0 3 (.fork 4 2 (.fork 3 2 (.fork 2 3 (.fork 1 3 (.fork 5 1 (.fork 0 2 (.fork 4 1 (.raw 5) (.fork 2 2 (.raw 5) (.net 6))) (.fork 7 1 (.net 4) (.net 7))) (.fork 0 2 (.fork 2 2 (.fork 1 2 (.raw 9) (.net 4)) (.net 4)) (.net 4))) (.fork 7 1 (.net 5) (.net 5))) (.fork 7 1 (.net 6) (.net 6))) (.fork 4 1 (.net 7) (.net 7))) (.fork 3 1 (.net 8) (.net 8))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.net 7)) (.net 8)) (.net 11)) (.net 4))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk0_0_1_ok : Covered (grp batch0 0) [191, 225, 227, 229, 231, 233, 235, 237] :=
  run_ok (grp batch0 0) [191, 225, 227, 229, 231, 233, 235, 237] chunk0_0_1 (by decide +kernel)

private def chunk0_0_2 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 3 (.fork 6 3 (.fork 2 3 (.fork 1 3 (.fork 3 3 (.fork 7 2 (.fork 6 2 (.fork 2 2 (.fork 1 2 (.fork 5 3 (.fork 0 3 (.fork 3 2 (.fork 5 2 (.fork 7 1 (.raw 5) (.fork 2 1 (.raw 5) (.fork 6 1 (.raw 5) (.fork 1 1 (.raw 6) (.net 5))))) (.fork 0 2 (.fork 2 1 (.raw 10) (.fork 1 1 (.raw 10) (.fork 3 1 (.net 4) (.net 4)))) (.fork 3 1 (.net 4) (.net 4)))) (.fork 5 2 (.fork 0 2 (.fork 7 1 (.raw 7) (.fork 2 1 (.raw 7) (.net 7))) (.net 7)) (.net 7))) (.fork 5 2 (.fork 3 1 (.fork 7 1 (.raw 4) (.net 4)) (.fork 7 1 (.net 4) (.net 4))) (.net 4))) (.fork 0 2 (.fork 3 1 (.fork 2 1 (.raw 9) (.net 4)) (.fork 2 1 (.net 7) (.net 7))) (.net 4))) (.fork 7 1 (.net 5) (.fork 6 1 (.net 4) (.net 4)))) (.fork 7 1 (.net 5) (.fork 6 1 (.net 4) (.net 4)))) (.fork 2 1 (.net 5) (.fork 1 1 (.net 4) (.net 4)))) (.fork 2 1 (.net 5) (.fork 1 1 (.net 4) (.net 4)))) (.fork 7 1 (.net 7) (.net 7))) (.fork 7 1 (.net 5) (.net 5))) (.fork 7 1 (.net 6) (.net 6))) (.fork 2 1 (.net 10) (.net 10))) (.fork 2 1 (.net 11) (.net 11)))))]
theorem chunk0_0_2_ok : Covered (grp batch0 0) [239] :=
  run_ok (grp batch0 0) [239] chunk0_0_2 (by decide +kernel)

private def chunk0_0_3 : List Tree := [(.raw 1), (.raw 1)]
theorem chunk0_0_3_ok : Covered (grp batch0 0) [241, 243, 245] :=
  run_ok (grp batch0 0) [241, 243, 245] chunk0_0_3 (by decide +kernel)

private def chunk0_0_4 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 3 (.fork 6 3 (.fork 2 3 (.fork 1 3 (.fork 4 3 (.fork 7 2 (.fork 6 2 (.fork 2 2 (.fork 1 2 (.fork 5 3 (.fork 0 3 (.fork 4 2 (.fork 5 2 (.fork 7 1 (.raw 5) (.fork 2 1 (.raw 5) (.fork 6 1 (.raw 5) (.fork 1 1 (.raw 6) (.net 5))))) (.fork 0 2 (.fork 2 1 (.raw 10) (.fork 1 1 (.raw 10) (.fork 4 1 (.net 4) (.net 4)))) (.fork 4 1 (.net 4) (.net 4)))) (.fork 5 2 (.fork 0 2 (.fork 7 1 (.raw 8) (.fork 2 1 (.raw 8) (.net 8))) (.net 8)) (.net 8))) (.fork 5 2 (.fork 4 1 (.fork 7 1 (.raw 4) (.net 4)) (.fork 7 1 (.net 4) (.net 4))) (.net 4))) (.fork 0 2 (.fork 4 1 (.fork 2 1 (.raw 9) (.net 4)) (.fork 2 1 (.net 8) (.net 8))) (.net 4))) (.fork 7 1 (.net 5) (.fork 6 1 (.net 4) (.net 4)))) (.fork 7 1 (.net 5) (.fork 6 1 (.net 4) (.net 4)))) (.fork 2 1 (.net 5) (.fork 1 1 (.net 4) (.net 4)))) (.fork 2 1 (.net 5) (.fork 1 1 (.net 4) (.net 4)))) (.fork 7 1 (.net 8) (.net 8))) (.fork 7 1 (.net 5) (.net 5))) (.fork 7 1 (.net 6) (.net 6))) (.fork 2 1 (.net 10) (.net 10))) (.fork 2 1 (.net 11) (.net 11)))))]
theorem chunk0_0_4_ok : Covered (grp batch0 0) [247] :=
  run_ok (grp batch0 0) [247] chunk0_0_4 (by decide +kernel)

private def chunk0_0_5 : List Tree := [(.raw 1), (.fork 5 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 0 2 (.fork 1 3 (.fork 4 3 (.fork 3 3 (.fork 1 2 (.fork 5 3 (.fork 4 2 (.fork 3 2 (.fork 7 3 (.fork 6 3 (.fork 0 1 (.fork 5 2 (.fork 4 1 (.raw 5) (.fork 7 2 (.raw 5) (.net 5))) (.fork 1 1 (.net 7) (.net 7))) (.fork 5 2 (.fork 7 2 (.fork 6 2 (.raw 4) (.net 4)) (.net 4)) (.net 4))) (.fork 1 1 (.net 10) (.net 10))) (.fork 1 1 (.net 11) (.net 11))) (.fork 4 1 (.net 7) (.net 7))) (.fork 3 1 (.net 8) (.net 8))) (.fork 4 1 (.net 4) (.net 8))) (.fork 4 1 (.net 4) (.net 4))) (.net 7)) (.net 8)) (.net 5)) (.net 4)))))]
theorem chunk0_0_5_ok : Covered (grp batch0 0) [249, 251] :=
  run_ok (grp batch0 0) [249, 251] chunk0_0_5 (by decide +kernel)


end Erdos151.Order67.Master.Price125
