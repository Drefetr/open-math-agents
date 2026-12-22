import order67_lean.master.Rows125Part8x0
import order67_lean.master.Rows125Part8x1

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch8 0) := chunk8_0_0_ok
private theorem row1 : Valid (grp batch8 1) := chunk8_1_0_ok
private theorem row2 : Valid (grp batch8 2) := chunk8_2_0_ok
private theorem row3 : Valid (grp batch8 3) := chunk8_3_0_ok
private theorem row4 : Valid (grp batch8 4) := chunk8_4_0_ok
private theorem row5 : Valid (grp batch8 5) := chunk8_5_0_ok
private theorem row6 : Valid (grp batch8 6) := chunk8_6_0_ok
private theorem row7 : Valid (grp batch8 7) := (combine (combine (combine (combine chunk8_7_0_ok chunk8_7_1_ok) chunk8_7_2_ok) chunk8_7_3_ok) chunk8_7_4_ok)
private theorem row8 : Valid (grp batch8 8) := chunk8_8_0_ok
private theorem row9 : Valid (grp batch8 9) := chunk8_9_0_ok
private theorem row10 : Valid (grp batch8 10) := chunk8_10_0_ok
private theorem row11 : Valid (grp batch8 11) := chunk8_11_0_ok
private theorem row12 : Valid (grp batch8 12) := chunk8_12_0_ok
private theorem row13 : Valid (grp batch8 13) := chunk8_13_0_ok
private theorem row14 : Valid (grp batch8 14) := chunk8_14_0_ok
private theorem row15 : Valid (grp batch8 15) := chunk8_15_0_ok
private theorem row16 : Valid (grp batch8 16) := chunk8_16_0_ok
private theorem row17 : Valid (grp batch8 17) := chunk8_17_0_ok
private theorem row18 : Valid (grp batch8 18) := chunk8_18_0_ok
private theorem row19 : Valid (grp batch8 19) := chunk8_19_0_ok
private theorem row20 : Valid (grp batch8 20) := chunk8_20_0_ok
private theorem row21 : Valid (grp batch8 21) := chunk8_21_0_ok
private theorem row22 : Valid (grp batch8 22) := chunk8_22_0_ok
private theorem row23 : Valid (grp batch8 23) := chunk8_23_0_ok
private theorem row24 : Valid (grp batch8 24) := chunk8_24_0_ok
private theorem row25 : Valid (grp batch8 25) := chunk8_25_0_ok
private theorem row26 : Valid (grp batch8 26) := chunk8_26_0_ok
private theorem row27 : Valid (grp batch8 27) := chunk8_27_0_ok
private theorem row28 : Valid (grp batch8 28) := chunk8_28_0_ok
private theorem row29 : Valid (grp batch8 29) := chunk8_29_0_ok
private theorem row30 : Valid (grp batch8 30) := chunk8_30_0_ok
private theorem row31 : Valid (grp batch8 31) := chunk8_31_0_ok
private theorem row32 : Valid (grp batch8 32) := chunk8_32_0_ok
private theorem row33 : Valid (grp batch8 33) := chunk8_33_0_ok

theorem cover8 : ∀ g ∈ batch8, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (extend row22 (extend row23 (extend row24 (extend row25 (extend row26 (extend row27 (extend row28 (extend row29 (extend row30 (extend row31 (extend row32 (extend row33 (show ∀ g ∈ ([] : List Group), Valid g from by simp)))))))))))))))))))))))))))))))))))

end Erdos151.Order67.Master.Price125
