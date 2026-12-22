import order67_lean.master.Rows125Part2x0
import order67_lean.master.Rows125Part2x1

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch2 0) := chunk2_0_0_ok
private theorem row1 : Valid (grp batch2 1) := chunk2_1_0_ok
private theorem row2 : Valid (grp batch2 2) := chunk2_2_0_ok
private theorem row3 : Valid (grp batch2 3) := chunk2_3_0_ok
private theorem row4 : Valid (grp batch2 4) := chunk2_4_0_ok
private theorem row5 : Valid (grp batch2 5) := chunk2_5_0_ok
private theorem row6 : Valid (grp batch2 6) := chunk2_6_0_ok
private theorem row7 : Valid (grp batch2 7) := chunk2_7_0_ok
private theorem row8 : Valid (grp batch2 8) := chunk2_8_0_ok
private theorem row9 : Valid (grp batch2 9) := chunk2_9_0_ok
private theorem row10 : Valid (grp batch2 10) := (combine (combine (combine (combine chunk2_10_0_ok chunk2_10_1_ok) chunk2_10_2_ok) chunk2_10_3_ok) chunk2_10_4_ok)
private theorem row11 : Valid (grp batch2 11) := chunk2_11_0_ok
private theorem row12 : Valid (grp batch2 12) := chunk2_12_0_ok
private theorem row13 : Valid (grp batch2 13) := chunk2_13_0_ok
private theorem row14 : Valid (grp batch2 14) := chunk2_14_0_ok
private theorem row15 : Valid (grp batch2 15) := chunk2_15_0_ok
private theorem row16 : Valid (grp batch2 16) := chunk2_16_0_ok
private theorem row17 : Valid (grp batch2 17) := chunk2_17_0_ok
private theorem row18 : Valid (grp batch2 18) := chunk2_18_0_ok
private theorem row19 : Valid (grp batch2 19) := chunk2_19_0_ok
private theorem row20 : Valid (grp batch2 20) := chunk2_20_0_ok
private theorem row21 : Valid (grp batch2 21) := chunk2_21_0_ok

theorem cover2 : ∀ g ∈ batch2, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (show ∀ g ∈ ([] : List Group), Valid g from by simp)))))))))))))))))))))))

end Erdos151.Order67.Master.Price125
