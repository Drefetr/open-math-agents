import order67_lean.master.Rows125Part4x0

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch4 0) := chunk4_0_0_ok
private theorem row1 : Valid (grp batch4 1) := chunk4_1_0_ok
private theorem row2 : Valid (grp batch4 2) := chunk4_2_0_ok
private theorem row3 : Valid (grp batch4 3) := chunk4_3_0_ok
private theorem row4 : Valid (grp batch4 4) := chunk4_4_0_ok
private theorem row5 : Valid (grp batch4 5) := chunk4_5_0_ok
private theorem row6 : Valid (grp batch4 6) := chunk4_6_0_ok
private theorem row7 : Valid (grp batch4 7) := chunk4_7_0_ok
private theorem row8 : Valid (grp batch4 8) := chunk4_8_0_ok
private theorem row9 : Valid (grp batch4 9) := chunk4_9_0_ok

theorem cover4 : ∀ g ∈ batch4, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (show ∀ g ∈ ([] : List Group), Valid g from by simp)))))))))))

end Erdos151.Order67.Master.Price125
