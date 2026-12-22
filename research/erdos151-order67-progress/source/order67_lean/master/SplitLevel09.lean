import order67_lean.master.Split09Parent00

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem allParentsOK_09 : AllParentsOK 9 childList09 childList08 splits_09 := by
  exact ⟨parentOK_09_0, parentOK_09_1, parentOK_09_2, parentOK_09_3, parentOK_09_4, parentOK_09_5, parentOK_09_6, parentOK_09_7, parentOK_09_8, parentOK_09_9, parentOK_09_10, parentOK_09_11, parentOK_09_12, parentOK_09_13, parentOK_09_14, parentOK_09_15, parentOK_09_16, parentOK_09_17, parentOK_09_18, parentOK_09_19, parentOK_09_20, parentOK_09_21, parentOK_09_22, parentOK_09_23, parentOK_09_24, trivial⟩

theorem parentsGood_09 : ParentsGood 9 childList08 := by
  exact ⟨goodB_sound goodP_09_0, goodB_sound goodP_09_1, goodB_sound goodP_09_2, goodB_sound goodP_09_3, goodB_sound goodP_09_4, goodB_sound goodP_09_5, goodB_sound goodP_09_6, goodB_sound goodP_09_7, goodB_sound goodP_09_8, goodB_sound goodP_09_9, goodB_sound goodP_09_10, goodB_sound goodP_09_11, goodB_sound goodP_09_12, goodB_sound goodP_09_13, goodB_sound goodP_09_14, goodB_sound goodP_09_15, goodB_sound goodP_09_16, goodB_sound goodP_09_17, goodB_sound goodP_09_18, goodB_sound goodP_09_19, goodB_sound goodP_09_20, goodB_sound goodP_09_21, goodB_sound goodP_09_22, goodB_sound goodP_09_23, goodB_sound goodP_09_24, trivial⟩

end Erdos151.Order67.Master.Region14
