import order67_lean.master.Split04ChecksAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem goodP_04_0 : goodB 4 (childList03[0]'(by decide)) = true := by decide +kernel
theorem parentOK_04_0 : SingleParentOK 4 childList04 (childList03[0]'(by decide)) segs_04_0 := by
  constructor
  · exact ⟨segCheck_04_0_0, trivial⟩
  · decide +kernel

end Erdos151.Order67.Master.Region14
