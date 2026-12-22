import order67_lean.master.Split03ChecksAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem goodP_03_0 : goodB 3 (childList02[0]'(by decide)) = true := by decide +kernel
theorem parentOK_03_0 : SingleParentOK 3 childList03 (childList02[0]'(by decide)) segs_03_0 := by
  constructor
  · exact ⟨segCheck_03_0_0, trivial⟩
  · decide +kernel

end Erdos151.Order67.Master.Region14
