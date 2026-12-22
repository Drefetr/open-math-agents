import order67_lean.master.Split05ChecksAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem goodP_05_0 : goodB 5 (childList04[0]'(by decide)) = true := by decide +kernel
theorem parentOK_05_0 : SingleParentOK 5 childList05 (childList04[0]'(by decide)) segs_05_0 := by
  constructor
  · exact ⟨segCheck_05_0_0, trivial⟩
  · decide +kernel

theorem goodP_05_1 : goodB 5 (childList04[1]'(by decide)) = true := by decide +kernel
theorem parentOK_05_1 : SingleParentOK 5 childList05 (childList04[1]'(by decide)) segs_05_1 := by
  constructor
  · exact ⟨segCheck_05_1_0, trivial⟩
  · decide +kernel

end Erdos151.Order67.Master.Region14
