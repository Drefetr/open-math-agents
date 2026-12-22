import order67_lean.master.Split06ChecksAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem goodP_06_0 : goodB 6 (childList05[0]'(by decide)) = true := by decide +kernel
theorem parentOK_06_0 : SingleParentOK 6 childList06 (childList05[0]'(by decide)) segs_06_0 := by
  constructor
  · exact ⟨segCheck_06_0_0, trivial⟩
  · decide +kernel

theorem goodP_06_1 : goodB 6 (childList05[1]'(by decide)) = true := by decide +kernel
theorem parentOK_06_1 : SingleParentOK 6 childList06 (childList05[1]'(by decide)) segs_06_1 := by
  constructor
  · exact ⟨segCheck_06_1_0, trivial⟩
  · decide +kernel

theorem goodP_06_2 : goodB 6 (childList05[2]'(by decide)) = true := by decide +kernel
theorem parentOK_06_2 : SingleParentOK 6 childList06 (childList05[2]'(by decide)) segs_06_2 := by
  constructor
  · exact ⟨segCheck_06_2_0, trivial⟩
  · decide +kernel

theorem goodP_06_3 : goodB 6 (childList05[3]'(by decide)) = true := by decide +kernel
theorem parentOK_06_3 : SingleParentOK 6 childList06 (childList05[3]'(by decide)) segs_06_3 := by
  constructor
  · exact ⟨segCheck_06_3_0, trivial⟩
  · decide +kernel

end Erdos151.Order67.Master.Region14
