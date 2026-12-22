import order67_lean.master.Split08Parent00

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem allParentsOK_08 : AllParentsOK 8 childList08 childList07 splits_08 := by
  exact ⟨parentOK_08_0, parentOK_08_1, parentOK_08_2, parentOK_08_3, parentOK_08_4, parentOK_08_5, parentOK_08_6, parentOK_08_7, parentOK_08_8, parentOK_08_9, parentOK_08_10, parentOK_08_11, parentOK_08_12, trivial⟩

theorem parentsGood_08 : ParentsGood 8 childList07 := by
  exact ⟨goodB_sound goodP_08_0, goodB_sound goodP_08_1, goodB_sound goodP_08_2, goodB_sound goodP_08_3, goodB_sound goodP_08_4, goodB_sound goodP_08_5, goodB_sound goodP_08_6, goodB_sound goodP_08_7, goodB_sound goodP_08_8, goodB_sound goodP_08_9, goodB_sound goodP_08_10, goodB_sound goodP_08_11, goodB_sound goodP_08_12, trivial⟩

end Erdos151.Order67.Master.Region14
