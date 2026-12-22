import order67_lean.master.Split02ChecksAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem goodP_02_0 : goodB 2 (childList01[0]'(by decide)) = true := by decide +kernel
theorem parentOK_02_0 : SingleParentOK 2 childList02 (childList01[0]'(by decide)) segs_02_0 := by
  constructor
  · exact ⟨segCheck_02_0_0, trivial⟩
  · decide +kernel

end Erdos151.Order67.Master.Region14
