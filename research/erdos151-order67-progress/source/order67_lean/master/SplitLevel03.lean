import order67_lean.master.Split03Parent00

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem allParentsOK_03 : AllParentsOK 3 childList03 childList02 splits_03 := by
  exact ⟨parentOK_03_0, trivial⟩

theorem parentsGood_03 : ParentsGood 3 childList02 := by
  exact ⟨goodB_sound goodP_03_0, trivial⟩

end Erdos151.Order67.Master.Region14
