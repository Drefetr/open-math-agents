import order67_lean.master.Rows125Part12x0
import order67_lean.master.Rows125Part12x1
import order67_lean.master.Rows125Part12x2
import order67_lean.master.Rows125Part12x3
import order67_lean.master.Rows125Part12x4
import order67_lean.master.Rows125Part12x5

namespace Erdos151.Order67.Master.Price125
open PathRank
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row0 : Valid (grp batch12 0) := chunk12_0_0_ok
private theorem row1 : Valid (grp batch12 1) := chunk12_1_0_ok
private theorem row2 : Valid (grp batch12 2) := chunk12_2_0_ok
private theorem row3 : Valid (grp batch12 3) := (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine chunk12_3_0_ok chunk12_3_1_ok) chunk12_3_2_ok) chunk12_3_3_ok) chunk12_3_4_ok) chunk12_3_5_ok) chunk12_3_6_ok) chunk12_3_7_ok) chunk12_3_8_ok) chunk12_3_9_ok) chunk12_3_10_ok) chunk12_3_11_ok) chunk12_3_12_ok) chunk12_3_13_ok) chunk12_3_14_ok)
private theorem row4 : Valid (grp batch12 4) := chunk12_4_0_ok
private theorem row5 : Valid (grp batch12 5) := chunk12_5_0_ok
private theorem row6 : Valid (grp batch12 6) := chunk12_6_0_ok
private theorem row7 : Valid (grp batch12 7) := chunk12_7_0_ok
private theorem row8 : Valid (grp batch12 8) := chunk12_8_0_ok
private theorem row9 : Valid (grp batch12 9) := chunk12_9_0_ok
private theorem row10 : Valid (grp batch12 10) := chunk12_10_0_ok
private theorem row11 : Valid (grp batch12 11) := chunk12_11_0_ok
private theorem row12 : Valid (grp batch12 12) := chunk12_12_0_ok
private theorem row13 : Valid (grp batch12 13) := chunk12_13_0_ok
private theorem row14 : Valid (grp batch12 14) := chunk12_14_0_ok
private theorem row15 : Valid (grp batch12 15) := chunk12_15_0_ok
private theorem row16 : Valid (grp batch12 16) := chunk12_16_0_ok
private theorem row17 : Valid (grp batch12 17) := chunk12_17_0_ok
private theorem row18 : Valid (grp batch12 18) := chunk12_18_0_ok
private theorem row19 : Valid (grp batch12 19) := chunk12_19_0_ok
private theorem row20 : Valid (grp batch12 20) := chunk12_20_0_ok
private theorem row21 : Valid (grp batch12 21) := chunk12_21_0_ok
private theorem row22 : Valid (grp batch12 22) := chunk12_22_0_ok
private theorem row23 : Valid (grp batch12 23) := chunk12_23_0_ok
private theorem row24 : Valid (grp batch12 24) := chunk12_24_0_ok
private theorem row25 : Valid (grp batch12 25) := chunk12_25_0_ok
private theorem row26 : Valid (grp batch12 26) := chunk12_26_0_ok
private theorem row27 : Valid (grp batch12 27) := (combine (combine (combine (combine (combine (combine (combine chunk12_27_0_ok chunk12_27_1_ok) chunk12_27_2_ok) chunk12_27_3_ok) chunk12_27_4_ok) chunk12_27_5_ok) chunk12_27_6_ok) chunk12_27_7_ok)
private theorem row28 : Valid (grp batch12 28) := chunk12_28_0_ok
private theorem row29 : Valid (grp batch12 29) := chunk12_29_0_ok
private theorem row30 : Valid (grp batch12 30) := chunk12_30_0_ok
private theorem row31 : Valid (grp batch12 31) := chunk12_31_0_ok
private theorem row32 : Valid (grp batch12 32) := chunk12_32_0_ok
private theorem row33 : Valid (grp batch12 33) := chunk12_33_0_ok
private theorem row34 : Valid (grp batch12 34) := chunk12_34_0_ok
private theorem row35 : Valid (grp batch12 35) := (combine (combine (combine chunk12_35_0_ok chunk12_35_1_ok) chunk12_35_2_ok) chunk12_35_3_ok)

theorem cover12 : ∀ g ∈ batch12, Valid g :=
  (extend row0 (extend row1 (extend row2 (extend row3 (extend row4 (extend row5 (extend row6 (extend row7 (extend row8 (extend row9 (extend row10 (extend row11 (extend row12 (extend row13 (extend row14 (extend row15 (extend row16 (extend row17 (extend row18 (extend row19 (extend row20 (extend row21 (extend row22 (extend row23 (extend row24 (extend row25 (extend row26 (extend row27 (extend row28 (extend row29 (extend row30 (extend row31 (extend row32 (extend row33 (extend row34 (extend row35 (show ∀ g ∈ ([] : List Group), Valid g from by simp)))))))))))))))))))))))))))))))))))))

end Erdos151.Order67.Master.Price125
