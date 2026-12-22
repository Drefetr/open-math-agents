import order67_lean.master.Rows125Part11x0

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch11 0) := chunk11_0_0_ok
private theorem row1 : Valid (grp batch11 1) := chunk11_1_0_ok
private theorem row2 : Valid (grp batch11 2) := chunk11_2_0_ok
private theorem row3 : Valid (grp batch11 3) := chunk11_3_0_ok
private theorem row4 : Valid (grp batch11 4) := chunk11_4_0_ok
private theorem row5 : Valid (grp batch11 5) := chunk11_5_0_ok
private theorem row6 : Valid (grp batch11 6) := chunk11_6_0_ok
private theorem row7 : Valid (grp batch11 7) := chunk11_7_0_ok
private theorem row8 : Valid (grp batch11 8) := chunk11_8_0_ok
private theorem row9 : Valid (grp batch11 9) := chunk11_9_0_ok
private theorem row10 : Valid (grp batch11 10) := chunk11_10_0_ok
private theorem row11 : Valid (grp batch11 11) := chunk11_11_0_ok
private theorem row12 : Valid (grp batch11 12) := chunk11_12_0_ok
private theorem row13 : Valid (grp batch11 13) := chunk11_13_0_ok
private theorem row14 : Valid (grp batch11 14) := chunk11_14_0_ok
private theorem row15 : Valid (grp batch11 15) := chunk11_15_0_ok
private theorem row16 : Valid (grp batch11 16) := chunk11_16_0_ok
private theorem row17 : Valid (grp batch11 17) := chunk11_17_0_ok
private theorem row18 : Valid (grp batch11 18) := chunk11_18_0_ok
private theorem row19 : Valid (grp batch11 19) := chunk11_19_0_ok
private theorem row20 : Valid (grp batch11 20) := chunk11_20_0_ok
private theorem row21 : Valid (grp batch11 21) := chunk11_21_0_ok
private theorem row22 : Valid (grp batch11 22) := chunk11_22_0_ok

theorem cover11 : ∀ g ∈ batch11, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (extend row22 (show ∀ g ∈ ([] : List Group), Valid g from by simp))))))))))))))))))))))))

end Erdos151.Order67.Master.Price125
