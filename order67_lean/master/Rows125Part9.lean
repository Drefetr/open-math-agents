import order67_lean.master.Rows125Part9x0
import order67_lean.master.Rows125Part9x1
import order67_lean.master.Rows125Part9x2
import order67_lean.master.Rows125Part9x3
import order67_lean.master.Rows125Part9x4
import order67_lean.master.Rows125Part9x5

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch9 0) := chunk9_0_0_ok
private theorem row1 : Valid (grp batch9 1) := chunk9_1_0_ok
private theorem row2 : Valid (grp batch9 2) := chunk9_2_0_ok
private theorem row3 : Valid (grp batch9 3) := chunk9_3_0_ok
private theorem row4 : Valid (grp batch9 4) := chunk9_4_0_ok
private theorem row5 : Valid (grp batch9 5) := chunk9_5_0_ok
private theorem row6 : Valid (grp batch9 6) := chunk9_6_0_ok
private theorem row7 : Valid (grp batch9 7) := chunk9_7_0_ok
private theorem row8 : Valid (grp batch9 8) := chunk9_8_0_ok
private theorem row9 : Valid (grp batch9 9) := chunk9_9_0_ok
private theorem row10 : Valid (grp batch9 10) := chunk9_10_0_ok
private theorem row11 : Valid (grp batch9 11) := chunk9_11_0_ok
private theorem row12 : Valid (grp batch9 12) := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine chunk9_12_0_ok chunk9_12_1_ok) chunk9_12_2_ok) chunk9_12_3_ok) chunk9_12_4_ok) chunk9_12_5_ok) chunk9_12_6_ok) chunk9_12_7_ok) chunk9_12_8_ok) chunk9_12_9_ok) chunk9_12_10_ok) chunk9_12_11_ok) chunk9_12_12_ok) chunk9_12_13_ok) chunk9_12_14_ok) chunk9_12_15_ok) chunk9_12_16_ok) chunk9_12_17_ok)
private theorem row13 : Valid (grp batch9 13) := chunk9_13_0_ok
private theorem row14 : Valid (grp batch9 14) := chunk9_14_0_ok
private theorem row15 : Valid (grp batch9 15) := chunk9_15_0_ok
private theorem row16 : Valid (grp batch9 16) := chunk9_16_0_ok
private theorem row17 : Valid (grp batch9 17) := chunk9_17_0_ok
private theorem row18 : Valid (grp batch9 18) := chunk9_18_0_ok
private theorem row19 : Valid (grp batch9 19) := (combine (combine (combine (combine (combine (combine (combine (combine chunk9_19_0_ok chunk9_19_1_ok) chunk9_19_2_ok) chunk9_19_3_ok) chunk9_19_4_ok) chunk9_19_5_ok) chunk9_19_6_ok) chunk9_19_7_ok) chunk9_19_8_ok)
private theorem row20 : Valid (grp batch9 20) := chunk9_20_0_ok
private theorem row21 : Valid (grp batch9 21) := chunk9_21_0_ok
private theorem row22 : Valid (grp batch9 22) := chunk9_22_0_ok

theorem cover9 : ∀ g ∈ batch9, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (extend row22 (show ∀ g ∈ ([] : List Group), Valid g from by simp))))))))))))))))))))))))

end Erdos151.Order67.Master.Price125
