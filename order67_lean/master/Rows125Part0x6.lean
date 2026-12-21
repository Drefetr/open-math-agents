import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_5_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.raw 1), (.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 6 3 (.fork 4 3 (.fork 3 3 (.fork 2 3 (.fork 5 3 (.fork 0 3 (.fork 6 2 (.fork 4 2 (.fork 3 2 (.fork 2 2 (.fork 5 2 (.fork 0 2 (.fork 4 1 (.raw 6) (.fork 3 1 (.raw 6) (.raw 1))) (.fork 4 1 (.fork 3 1 (.raw 6) (.raw 1)) (.raw 1))) (.fork 0 2 (.fork 4 1 (.fork 3 1 (.raw 10) (.raw 1)) (.raw 1)) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))]
theorem chunk0_5_0_ok : Covered (grp batch0 5) [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125] :=
  run_ok (grp batch0 5) [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125] chunk0_5_0 (by decide +kernel)

private def chunk0_5_1 : List Tree := [(.fork 1 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 5 2 (.fork 6 3 (.fork 4 3 (.fork 3 3 (.fork 2 3 (.fork 1 3 (.fork 0 3 (.fork 6 2 (.fork 4 2 (.fork 3 2 (.fork 2 2 (.fork 5 1 (.fork 0 2 (.fork 4 1 (.fork 1 2 (.raw 6) (.fork 2 1 (.raw 5) (.net 5))) (.fork 1 2 (.fork 3 1 (.raw 6) (.fork 2 1 (.raw 7) (.net 6))) (.net 5))) (.fork 4 1 (.fork 3 1 (.net 4) (.net 4)) (.net 4))) (.fork 0 2 (.fork 4 1 (.fork 3 1 (.net 10) (.net 4)) (.net 4)) (.net 4))) (.fork 6 1 (.net 6) (.net 6))) (.fork 2 1 (.net 7) (.net 7))) (.fork 2 1 (.net 8) (.net 8))) (.fork 2 1 (.net 10) (.net 10))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 5) (.net 5))) (.net 6)) (.net 7)) (.net 8)) (.net 10)) (.net 4)))), (.raw 1), (.raw 1)]
theorem chunk0_5_1_ok : Covered (grp batch0 5) [127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185] :=
  run_ok (grp batch0 5) [127, 161, 163, 165, 167, 169, 171, 173, 175, 177, 179, 181, 183, 185] chunk0_5_1 (by decide +kernel)

private def chunk0_5_2 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 3 (.fork 4 3 (.fork 3 3 (.fork 1 3 (.fork 5 3 (.fork 0 3 (.fork 7 2 (.fork 4 2 (.fork 3 2 (.fork 1 2 (.fork 5 2 (.fork 0 2 (.fork 4 1 (.raw 5) (.fork 3 1 (.raw 5) (.raw 1))) (.fork 4 1 (.fork 3 1 (.raw 5) (.raw 1)) (.raw 1))) (.fork 0 2 (.fork 4 1 (.fork 3 1 (.raw 11) (.raw 1)) (.raw 1)) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)))), (.raw 1)]
theorem chunk0_5_2_ok : Covered (grp batch0 5) [187, 189] :=
  run_ok (grp batch0 5) [187, 189] chunk0_5_2 (by decide +kernel)

private def chunk0_5_3 : List Tree := [(.fork 2 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 5 2 (.fork 7 3 (.fork 4 3 (.fork 3 3 (.fork 1 3 (.fork 2 3 (.fork 0 3 (.fork 7 2 (.fork 4 2 (.fork 3 2 (.fork 1 2 (.fork 5 1 (.fork 0 2 (.fork 4 1 (.fork 2 2 (.raw 5) (.fork 1 1 (.raw 6) (.net 6))) (.fork 2 2 (.fork 3 1 (.raw 5) (.fork 1 1 (.raw 7) (.net 5))) (.net 6))) (.fork 4 1 (.fork 3 1 (.net 4) (.net 4)) (.net 4))) (.fork 0 2 (.fork 4 1 (.fork 3 1 (.net 11) (.net 4)) (.net 4)) (.net 4))) (.fork 7 1 (.net 5) (.net 5))) (.fork 1 1 (.net 7) (.net 7))) (.fork 1 1 (.net 8) (.net 8))) (.fork 1 1 (.net 11) (.net 11))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 6) (.net 6))) (.net 5)) (.net 7)) (.net 8)) (.net 11)) (.net 4)))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk0_5_3_ok : Covered (grp batch0 5) [191, 225, 227, 229, 231, 233, 235, 237] :=
  run_ok (grp batch0 5) [191, 225, 227, 229, 231, 233, 235, 237] chunk0_5_3 (by decide +kernel)

private def chunk0_5_4 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 5 3 (.fork 0 3 (.fork 7 2 (.fork 6 2 (.fork 3 2 (.fork 2 2 (.fork 1 2 (.fork 5 2 (.fork 0 2 (.fork 3 1 (.fork 7 1 (.raw 6) (.fork 1 1 (.raw 6) (.net 5))) (.fork 7 1 (.fork 1 1 (.raw 6) (.net 4)) (.net 4))) (.fork 3 1 (.net 4) (.net 4))) (.fork 3 1 (.net 4) (.net 4))) (.net 5)) (.net 6)) (.net 7)) (.net 10)) (.net 11)) (.net 4)) (.net 4)))), (.raw 1), (.raw 1), (.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 5 3 (.fork 0 3 (.fork 7 2 (.fork 6 2 (.fork 4 2 (.fork 2 2 (.fork 1 2 (.fork 5 2 (.fork 0 2 (.fork 4 1 (.fork 7 1 (.raw 6) (.fork 1 1 (.raw 6) (.net 5))) (.fork 7 1 (.fork 1 1 (.raw 6) (.net 4)) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.net 5)) (.net 6)) (.net 8)) (.net 10)) (.net 11)) (.net 4)) (.net 4)))), (.raw 1)]
theorem chunk0_5_4_ok : Covered (grp batch0 5) [239, 241, 243, 245, 247, 249] :=
  run_ok (grp batch0 5) [239, 241, 243, 245, 247, 249] chunk0_5_4 (by decide +kernel)

private def chunk0_5_5 : List Tree := [(.fork 6 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 0 2 (.fork 7 3 (.fork 4 3 (.fork 3 3 (.fork 1 3 (.fork 6 3 (.fork 5 3 (.fork 7 2 (.fork 4 2 (.fork 3 2 (.fork 1 2 (.fork 0 1 (.fork 5 2 (.fork 4 1 (.fork 6 2 (.raw 5) (.fork 7 1 (.raw 10) (.net 10))) (.fork 6 2 (.fork 3 1 (.raw 5) (.fork 7 1 (.raw 5) (.net 7))) (.net 10))) (.fork 4 1 (.fork 3 1 (.net 4) (.net 4)) (.net 4))) (.fork 5 2 (.fork 4 1 (.fork 3 1 (.net 5) (.net 4)) (.net 4)) (.net 4))) (.fork 7 1 (.net 5) (.net 5))) (.fork 7 1 (.net 7) (.net 7))) (.fork 7 1 (.net 8) (.net 8))) (.fork 1 1 (.net 11) (.net 11))) (.fork 4 1 (.net 4) (.net 8))) (.fork 4 1 (.net 10) (.net 10))) (.net 5)) (.net 7)) (.net 8)) (.net 11)) (.net 4))))]
theorem chunk0_5_5_ok : Covered (grp batch0 5) [251] :=
  run_ok (grp batch0 5) [251] chunk0_5_5 (by decide +kernel)


end Erdos151.Order67.Master.Price125
