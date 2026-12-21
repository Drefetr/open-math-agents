import order67_lean.master.Rows125Part1x0

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch1 0) := chunk1_0_0_ok
private theorem row1 : Valid (grp batch1 1) := chunk1_1_0_ok
private theorem row2 : Valid (grp batch1 2) := chunk1_2_0_ok
private theorem row3 : Valid (grp batch1 3) := chunk1_3_0_ok
private theorem row4 : Valid (grp batch1 4) := chunk1_4_0_ok
private theorem row5 : Valid (grp batch1 5) := chunk1_5_0_ok
private theorem row6 : Valid (grp batch1 6) := chunk1_6_0_ok
private theorem row7 : Valid (grp batch1 7) := chunk1_7_0_ok
private theorem row8 : Valid (grp batch1 8) := chunk1_8_0_ok

theorem cover1 : ∀ g ∈ batch1, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (show ∀ g ∈ ([] : List Group), Valid g from by simp))))))))))

end Erdos151.Order67.Master.Price125
