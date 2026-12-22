import order67_lean.master.Split05Parent00

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem allParentsOK_05 : AllParentsOK 5 childList05 childList04 splits_05 := by
  exact ⟨parentOK_05_0, parentOK_05_1, trivial⟩

theorem parentsGood_05 : ParentsGood 5 childList04 := by
  exact ⟨goodB_sound goodP_05_0, goodB_sound goodP_05_1, trivial⟩

end Erdos151.Order67.Master.Region14
