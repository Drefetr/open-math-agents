import order67_lean.master.Rows125Part5x0

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch5 0) := chunk5_0_0_ok
private theorem row1 : Valid (grp batch5 1) := chunk5_1_0_ok
private theorem row2 : Valid (grp batch5 2) := chunk5_2_0_ok
private theorem row3 : Valid (grp batch5 3) := (combine chunk5_3_0_ok chunk5_3_1_ok)
private theorem row4 : Valid (grp batch5 4) := chunk5_4_0_ok
private theorem row5 : Valid (grp batch5 5) := chunk5_5_0_ok
private theorem row6 : Valid (grp batch5 6) := chunk5_6_0_ok
private theorem row7 : Valid (grp batch5 7) := chunk5_7_0_ok
private theorem row8 : Valid (grp batch5 8) := chunk5_8_0_ok
private theorem row9 : Valid (grp batch5 9) := chunk5_9_0_ok
private theorem row10 : Valid (grp batch5 10) := chunk5_10_0_ok
private theorem row11 : Valid (grp batch5 11) := chunk5_11_0_ok
private theorem row12 : Valid (grp batch5 12) := chunk5_12_0_ok
private theorem row13 : Valid (grp batch5 13) := chunk5_13_0_ok
private theorem row14 : Valid (grp batch5 14) := chunk5_14_0_ok
private theorem row15 : Valid (grp batch5 15) := chunk5_15_0_ok
private theorem row16 : Valid (grp batch5 16) := chunk5_16_0_ok
private theorem row17 : Valid (grp batch5 17) := chunk5_17_0_ok
private theorem row18 : Valid (grp batch5 18) := chunk5_18_0_ok
private theorem row19 : Valid (grp batch5 19) := chunk5_19_0_ok
private theorem row20 : Valid (grp batch5 20) := chunk5_20_0_ok
private theorem row21 : Valid (grp batch5 21) := (combine chunk5_21_0_ok chunk5_21_1_ok)

theorem cover5 : ∀ g ∈ batch5, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (show ∀ g ∈ ([] : List Group), Valid g from by simp)))))))))))))))))))))))

end Erdos151.Order67.Master.Price125
