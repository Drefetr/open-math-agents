import order67_lean.master.Split02Parent00

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem allParentsOK_02 : AllParentsOK 2 childList02 childList01 splits_02 := by
  exact ⟨parentOK_02_0, trivial⟩

theorem parentsGood_02 : ParentsGood 2 childList01 := by
  exact ⟨goodB_sound goodP_02_0, trivial⟩

end Erdos151.Order67.Master.Region14
