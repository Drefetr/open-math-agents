import order67_lean.master.Split07Parent00

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem allParentsOK_07 : AllParentsOK 7 childList07 childList06 splits_07 := by
  exact ⟨parentOK_07_0, parentOK_07_1, parentOK_07_2, parentOK_07_3, parentOK_07_4, parentOK_07_5, parentOK_07_6, trivial⟩

theorem parentsGood_07 : ParentsGood 7 childList06 := by
  exact ⟨goodB_sound goodP_07_0, goodB_sound goodP_07_1, goodB_sound goodP_07_2, goodB_sound goodP_07_3, goodB_sound goodP_07_4, goodB_sound goodP_07_5, goodB_sound goodP_07_6, trivial⟩

end Erdos151.Order67.Master.Region14
