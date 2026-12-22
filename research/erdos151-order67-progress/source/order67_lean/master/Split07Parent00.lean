import order67_lean.master.Split07ChecksAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem goodP_07_0 : goodB 7 (childList06[0]'(by decide)) = true := by decide +kernel
theorem parentOK_07_0 : SingleParentOK 7 childList07 (childList06[0]'(by decide)) segs_07_0 := by
  constructor
  · exact ⟨segCheck_07_0_0, trivial⟩
  · decide +kernel

theorem goodP_07_1 : goodB 7 (childList06[1]'(by decide)) = true := by decide +kernel
theorem parentOK_07_1 : SingleParentOK 7 childList07 (childList06[1]'(by decide)) segs_07_1 := by
  constructor
  · exact ⟨segCheck_07_1_0, trivial⟩
  · decide +kernel

theorem goodP_07_2 : goodB 7 (childList06[2]'(by decide)) = true := by decide +kernel
theorem parentOK_07_2 : SingleParentOK 7 childList07 (childList06[2]'(by decide)) segs_07_2 := by
  constructor
  · exact ⟨segCheck_07_2_0, trivial⟩
  · decide +kernel

theorem goodP_07_3 : goodB 7 (childList06[3]'(by decide)) = true := by decide +kernel
theorem parentOK_07_3 : SingleParentOK 7 childList07 (childList06[3]'(by decide)) segs_07_3 := by
  constructor
  · exact ⟨segCheck_07_3_0, trivial⟩
  · decide +kernel

theorem goodP_07_4 : goodB 7 (childList06[4]'(by decide)) = true := by decide +kernel
theorem parentOK_07_4 : SingleParentOK 7 childList07 (childList06[4]'(by decide)) segs_07_4 := by
  constructor
  · exact ⟨segCheck_07_4_0, trivial⟩
  · decide +kernel

theorem goodP_07_5 : goodB 7 (childList06[5]'(by decide)) = true := by decide +kernel
theorem parentOK_07_5 : SingleParentOK 7 childList07 (childList06[5]'(by decide)) segs_07_5 := by
  constructor
  · exact ⟨segCheck_07_5_0, trivial⟩
  · decide +kernel

theorem goodP_07_6 : goodB 7 (childList06[6]'(by decide)) = true := by decide +kernel
theorem parentOK_07_6 : SingleParentOK 7 childList07 (childList06[6]'(by decide)) segs_07_6 := by
  constructor
  · exact ⟨segCheck_07_6_0, trivial⟩
  · decide +kernel

end Erdos151.Order67.Master.Region14
