import order67_lean.master.Rows125Part10x0
import order67_lean.master.Rows125Part10x1

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch10 0) := chunk10_0_0_ok
private theorem row1 : Valid (grp batch10 1) := chunk10_1_0_ok
private theorem row2 : Valid (grp batch10 2) := chunk10_2_0_ok
private theorem row3 : Valid (grp batch10 3) := chunk10_3_0_ok
private theorem row4 : Valid (grp batch10 4) := chunk10_4_0_ok
private theorem row5 : Valid (grp batch10 5) := chunk10_5_0_ok
private theorem row6 : Valid (grp batch10 6) := chunk10_6_0_ok
private theorem row7 : Valid (grp batch10 7) := chunk10_7_0_ok
private theorem row8 : Valid (grp batch10 8) := (combine chunk10_8_0_ok chunk10_8_1_ok)
private theorem row9 : Valid (grp batch10 9) := chunk10_9_0_ok
private theorem row10 : Valid (grp batch10 10) := chunk10_10_0_ok
private theorem row11 : Valid (grp batch10 11) := chunk10_11_0_ok
private theorem row12 : Valid (grp batch10 12) := chunk10_12_0_ok
private theorem row13 : Valid (grp batch10 13) := chunk10_13_0_ok
private theorem row14 : Valid (grp batch10 14) := chunk10_14_0_ok
private theorem row15 : Valid (grp batch10 15) := chunk10_15_0_ok
private theorem row16 : Valid (grp batch10 16) := chunk10_16_0_ok
private theorem row17 : Valid (grp batch10 17) := chunk10_17_0_ok
private theorem row18 : Valid (grp batch10 18) := chunk10_18_0_ok
private theorem row19 : Valid (grp batch10 19) := chunk10_19_0_ok
private theorem row20 : Valid (grp batch10 20) := chunk10_20_0_ok
private theorem row21 : Valid (grp batch10 21) := chunk10_21_0_ok
private theorem row22 : Valid (grp batch10 22) := chunk10_22_0_ok
private theorem row23 : Valid (grp batch10 23) := chunk10_23_0_ok
private theorem row24 : Valid (grp batch10 24) := chunk10_24_0_ok
private theorem row25 : Valid (grp batch10 25) := chunk10_25_0_ok
private theorem row26 : Valid (grp batch10 26) := chunk10_26_0_ok
private theorem row27 : Valid (grp batch10 27) := chunk10_27_0_ok
private theorem row28 : Valid (grp batch10 28) := chunk10_28_0_ok
private theorem row29 : Valid (grp batch10 29) := chunk10_29_0_ok
private theorem row30 : Valid (grp batch10 30) := chunk10_30_0_ok
private theorem row31 : Valid (grp batch10 31) := chunk10_31_0_ok

theorem cover10 : ∀ g ∈ batch10, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (extend row22 (extend row23 (extend row24 (extend row25 (extend row26 (extend row27 (extend row28 (extend row29 (extend row30 (extend row31 (show ∀ g ∈ ([] : List Group), Valid g from by simp)))))))))))))))))))))))))))))))))

end Erdos151.Order67.Master.Price125
