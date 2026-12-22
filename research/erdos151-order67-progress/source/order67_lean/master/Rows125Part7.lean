import order67_lean.master.Rows125Part7x0
import order67_lean.master.Rows125Part7x1

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch7 0) := chunk7_0_0_ok
private theorem row1 : Valid (grp batch7 1) := chunk7_1_0_ok
private theorem row2 : Valid (grp batch7 2) := chunk7_2_0_ok
private theorem row3 : Valid (grp batch7 3) := chunk7_3_0_ok
private theorem row4 : Valid (grp batch7 4) := chunk7_4_0_ok
private theorem row5 : Valid (grp batch7 5) := chunk7_5_0_ok
private theorem row6 : Valid (grp batch7 6) := chunk7_6_0_ok
private theorem row7 : Valid (grp batch7 7) := chunk7_7_0_ok
private theorem row8 : Valid (grp batch7 8) := (combine chunk7_8_0_ok chunk7_8_1_ok)
private theorem row9 : Valid (grp batch7 9) := chunk7_9_0_ok
private theorem row10 : Valid (grp batch7 10) := chunk7_10_0_ok
private theorem row11 : Valid (grp batch7 11) := chunk7_11_0_ok
private theorem row12 : Valid (grp batch7 12) := chunk7_12_0_ok
private theorem row13 : Valid (grp batch7 13) := (combine chunk7_13_0_ok chunk7_13_1_ok)
private theorem row14 : Valid (grp batch7 14) := (combine chunk7_14_0_ok chunk7_14_1_ok)

theorem cover7 : ∀ g ∈ batch7, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (show ∀ g ∈ ([] : List Group), Valid g from by simp))))))))))))))))

end Erdos151.Order67.Master.Price125
