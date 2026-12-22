import order67_lean.master.Split04Parent00

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem allParentsOK_04 : AllParentsOK 4 childList04 childList03 splits_04 := by
  exact ⟨parentOK_04_0, trivial⟩

theorem parentsGood_04 : ParentsGood 4 childList03 := by
  exact ⟨goodB_sound goodP_04_0, trivial⟩

end Erdos151.Order67.Master.Region14
