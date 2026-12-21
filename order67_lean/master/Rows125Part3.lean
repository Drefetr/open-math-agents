import order67_lean.master.Rows125Part3x0

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch3 0) := chunk3_0_0_ok
private theorem row1 : Valid (grp batch3 1) := chunk3_1_0_ok
private theorem row2 : Valid (grp batch3 2) := chunk3_2_0_ok
private theorem row3 : Valid (grp batch3 3) := chunk3_3_0_ok
private theorem row4 : Valid (grp batch3 4) := chunk3_4_0_ok
private theorem row5 : Valid (grp batch3 5) := chunk3_5_0_ok
private theorem row6 : Valid (grp batch3 6) := chunk3_6_0_ok
private theorem row7 : Valid (grp batch3 7) := chunk3_7_0_ok
private theorem row8 : Valid (grp batch3 8) := chunk3_8_0_ok

theorem cover3 : ∀ g ∈ batch3, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (show ∀ g ∈ ([] : List Group), Valid g from by simp))))))))))

end Erdos151.Order67.Master.Price125
