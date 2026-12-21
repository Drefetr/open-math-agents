import order67_lean.master.Rows125Part6x0

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch6 0) := chunk6_0_0_ok
private theorem row1 : Valid (grp batch6 1) := chunk6_1_0_ok
private theorem row2 : Valid (grp batch6 2) := chunk6_2_0_ok
private theorem row3 : Valid (grp batch6 3) := chunk6_3_0_ok
private theorem row4 : Valid (grp batch6 4) := chunk6_4_0_ok
private theorem row5 : Valid (grp batch6 5) := chunk6_5_0_ok
private theorem row6 : Valid (grp batch6 6) := chunk6_6_0_ok
private theorem row7 : Valid (grp batch6 7) := (combine chunk6_7_0_ok chunk6_7_1_ok)
private theorem row8 : Valid (grp batch6 8) := chunk6_8_0_ok
private theorem row9 : Valid (grp batch6 9) := chunk6_9_0_ok
private theorem row10 : Valid (grp batch6 10) := chunk6_10_0_ok
private theorem row11 : Valid (grp batch6 11) := chunk6_11_0_ok
private theorem row12 : Valid (grp batch6 12) := chunk6_12_0_ok
private theorem row13 : Valid (grp batch6 13) := chunk6_13_0_ok
private theorem row14 : Valid (grp batch6 14) := (combine chunk6_14_0_ok chunk6_14_1_ok)
private theorem row15 : Valid (grp batch6 15) := chunk6_15_0_ok
private theorem row16 : Valid (grp batch6 16) := chunk6_16_0_ok
private theorem row17 : Valid (grp batch6 17) := chunk6_17_0_ok
private theorem row18 : Valid (grp batch6 18) := chunk6_18_0_ok
private theorem row19 : Valid (grp batch6 19) := chunk6_19_0_ok
private theorem row20 : Valid (grp batch6 20) := chunk6_20_0_ok
private theorem row21 : Valid (grp batch6 21) := chunk6_21_0_ok

theorem cover6 : ∀ g ∈ batch6, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (show ∀ g ∈ ([] : List Group), Valid g from by simp)))))))))))))))))))))))

end Erdos151.Order67.Master.Price125
