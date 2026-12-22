import order67_lean.master.Pieces125

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def chunk0_1_0 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 3 (.fork 0 3 (.fork 4 2 (.fork 3 2 (.fork 6 3 (.fork 1 3 (.fork 5 2 (.fork 0 2 (.fork 6 2 (.raw 5) (.fork 1 2 (.raw 7) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)))))), (.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 5 3 (.fork 0 3 (.fork 4 2 (.fork 3 2 (.fork 7 3 (.fork 2 3 (.fork 5 2 (.fork 0 2 (.fork 7 2 (.raw 6) (.fork 2 2 (.raw 7) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))))]
theorem chunk0_1_0_ok : Covered (grp batch0 1) [99, 107, 115, 123, 165, 173, 181, 189] :=
  run_ok (grp batch0 1) [99, 107, 115, 123, 165, 173, 181, 189] chunk0_1_0 (by decide +kernel)

private def chunk0_2_0 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 6 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 5 3 (.fork 0 3 (.fork 4 2 (.fork 3 2 (.fork 6 3 (.fork 2 3 (.fork 5 2 (.fork 0 2 (.fork 6 2 (.raw 6) (.fork 2 2 (.raw 7) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)))))), (.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 1 1 (.raw 1) (.fork 5 3 (.fork 0 3 (.fork 4 2 (.fork 3 2 (.fork 7 3 (.fork 1 3 (.fork 5 2 (.fork 0 2 (.fork 7 2 (.raw 5) (.fork 1 2 (.raw 7) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))))]
theorem chunk0_2_0_ok : Covered (grp batch0 2) [101, 109, 117, 125, 163, 171, 179, 187] :=
  run_ok (grp batch0 2) [101, 109, 117, 125, 163, 171, 179, 187] chunk0_2_0 (by decide +kernel)

private def chunk0_3_0 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 6 3 (.fork 4 3 (.fork 3 3 (.fork 5 3 (.fork 0 3 (.fork 6 2 (.fork 4 2 (.fork 3 2 (.fork 2 3 (.fork 5 2 (.fork 0 2 (.fork 2 2 (.raw 7) (.fork 6 1 (.raw 6) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.fork 4 1 (.net 7) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1))))), (.fork 0 1 (.raw 1) (.fork 5 1 (.raw 1) (.fork 7 1 (.raw 1) (.fork 4 3 (.fork 3 3 (.fork 1 3 (.fork 5 3 (.fork 0 3 (.fork 4 2 (.fork 3 2 (.fork 1 2 (.fork 7 3 (.fork 5 2 (.fork 0 2 (.fork 7 2 (.raw 5) (.fork 1 1 (.raw 7) (.raw 1))) (.fork 4 1 (.net 4) (.raw 1))) (.fork 4 1 (.net 5) (.raw 1))) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)) (.raw 1)))))]
theorem chunk0_3_0_ok : Covered (grp batch0 3) [37, 45, 53, 61, 101, 109, 117, 125, 161, 163, 169, 171, 177, 179, 185, 187] :=
  run_ok (grp batch0 3) [37, 45, 53, 61, 101, 109, 117, 125, 161, 163, 169, 171, 177, 179, 185, 187] chunk0_3_0 (by decide +kernel)

private def chunk0_4_0 : List Tree := [(.raw 1), (.raw 1), (.raw 1), (.fork 1 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 1 3 (.fork 6 2 (.fork 4 2 (.fork 3 2 (.fork 0 3 (.fork 2 3 (.fork 5 1 (.fork 0 2 (.fork 4 1 (.fork 1 2 (.raw 6) (.net 5)) (.fork 6 1 (.net 5) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 7) (.net 4))) (.fork 6 1 (.net 6) (.net 6))) (.fork 4 1 (.net 4) (.net 4))) (.net 7)) (.net 8)) (.net 10)) (.net 5))))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk0_4_0_ok : Covered (grp batch0 4) [39, 47, 55, 63, 103, 111, 119, 127, 165, 167, 173, 175, 181, 183, 189] :=
  run_ok (grp batch0 4) [39, 47, 55, 63, 103, 111, 119, 127, 165, 167, 173, 175, 181, 183, 189] chunk0_4_0 (by decide +kernel)

private def chunk0_4_1 : List Tree := [(.fork 0 1 (.raw 1) (.fork 2 1 (.raw 1) (.fork 5 2 (.fork 7 3 (.fork 4 3 (.fork 3 3 (.fork 1 3 (.fork 7 2 (.fork 0 3 (.fork 4 2 (.fork 3 2 (.fork 1 2 (.fork 2 3 (.fork 5 1 (.fork 0 2 (.fork 4 1 (.raw 5) (.fork 3 1 (.raw 5) (.fork 2 2 (.raw 5) (.net 4)))) (.fork 4 1 (.fork 2 2 (.raw 4) (.net 4)) (.fork 3 1 (.net 4) (.net 4)))) (.fork 0 2 (.fork 2 2 (.fork 4 1 (.raw 7) (.fork 3 1 (.raw 8) (.net 4))) (.fork 4 1 (.net 4) (.net 4))) (.fork 4 1 (.net 4) (.net 4)))) (.fork 7 1 (.net 6) (.fork 4 1 (.net 6) (.net 6)))) (.fork 7 1 (.net 5) (.net 5))) (.fork 5 1 (.fork 4 1 (.net 7) (.net 7)) (.net 7))) (.fork 5 1 (.fork 3 1 (.net 8) (.net 8)) (.net 8))) (.fork 4 1 (.net 4) (.fork 3 1 (.net 4) (.net 4)))) (.fork 1 1 (.net 7) (.net 11))) (.net 5)) (.net 7)) (.net 8)) (.net 11)) (.net 4)))), (.raw 1), (.raw 1), (.raw 1)]
theorem chunk0_4_1_ok : Covered (grp batch0 4) [191, 225, 227, 229, 231, 233, 235, 237] :=
  run_ok (grp batch0 4) [191, 225, 227, 229, 231, 233, 235, 237] chunk0_4_1 (by decide +kernel)

private def chunk0_4_2 : List Tree := [(.fork 5 1 (.raw 1) (.fork 0 1 (.raw 1) (.fork 6 3 (.fork 3 3 (.fork 1 3 (.fork 7 2 (.fork 2 2 (.fork 5 3 (.fork 0 3 (.fork 6 2 (.fork 3 2 (.fork 1 2 (.fork 5 2 (.fork 0 2 (.fork 3 1 (.raw 5) (.fork 7 1 (.raw 5) (.fork 2 1 (.raw 5) (.net 6)))) (.fork 3 1 (.fork 7 1 (.raw 4) (.net 4)) (.fork 7 1 (.net 4) (.net 4)))) (.fork 0 2 (.fork 3 1 (.fork 2 1 (.raw 9) (.net 4)) (.fork 2 1 (.net 4) (.net 4))) (.net 4))) (.fork 7 1 (.net 5) (.net 5))) (.fork 7 1 (.net 7) (.net 7))) (.fork 2 1 (.net 10) (.net 10))) (.fork 3 1 (.net 4) (.net 4))) (.fork 3 1 (.net 4) (.net 7))) (.fork 7 1 (.net 4) (.net 4))) (.fork 2 1 (.net 4) (.net 4))) (.net 5)) (.net 7)) (.net 10)))), (.raw 1), (.raw 1)]
theorem chunk0_4_2_ok : Covered (grp batch0 4) [239, 241, 243, 245] :=
  run_ok (grp batch0 4) [239, 241, 243, 245] chunk0_4_2 (by decide +kernel)


end Erdos151.Order67.Master.Price125
