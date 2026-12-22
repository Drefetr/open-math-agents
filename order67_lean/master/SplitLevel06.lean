import order67_lean.master.Split06Parent00

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem allParentsOK_06 : AllParentsOK 6 childList06 childList05 splits_06 := by
  exact ⟨parentOK_06_0, parentOK_06_1, parentOK_06_2, parentOK_06_3, trivial⟩

theorem parentsGood_06 : ParentsGood 6 childList05 := by
  exact ⟨goodB_sound goodP_06_0, goodB_sound goodP_06_1, goodB_sound goodP_06_2, goodB_sound goodP_06_3, trivial⟩

end Erdos151.Order67.Master.Region14
