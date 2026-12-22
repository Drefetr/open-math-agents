import order67_lean.master.Split08ChecksAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem goodP_08_0 : goodB 8 (childList07[0]'(by decide)) = true := by decide +kernel
theorem parentOK_08_0 : SingleParentOK 8 childList08 (childList07[0]'(by decide)) segs_08_0 := by
  constructor
  · exact trivial
  · decide +kernel

theorem goodP_08_1 : goodB 8 (childList07[1]'(by decide)) = true := by decide +kernel
theorem parentOK_08_1 : SingleParentOK 8 childList08 (childList07[1]'(by decide)) segs_08_1 := by
  constructor
  · exact trivial
  · decide +kernel

theorem goodP_08_2 : goodB 8 (childList07[2]'(by decide)) = true := by decide +kernel
theorem parentOK_08_2 : SingleParentOK 8 childList08 (childList07[2]'(by decide)) segs_08_2 := by
  constructor
  · exact trivial
  · decide +kernel

theorem goodP_08_3 : goodB 8 (childList07[3]'(by decide)) = true := by decide +kernel
theorem parentOK_08_3 : SingleParentOK 8 childList08 (childList07[3]'(by decide)) segs_08_3 := by
  constructor
  · exact ⟨segCheck_08_3_0, trivial⟩
  · decide +kernel

theorem goodP_08_4 : goodB 8 (childList07[4]'(by decide)) = true := by decide +kernel
theorem parentOK_08_4 : SingleParentOK 8 childList08 (childList07[4]'(by decide)) segs_08_4 := by
  constructor
  · exact ⟨segCheck_08_4_0, trivial⟩
  · decide +kernel

theorem goodP_08_5 : goodB 8 (childList07[5]'(by decide)) = true := by decide +kernel
theorem parentOK_08_5 : SingleParentOK 8 childList08 (childList07[5]'(by decide)) segs_08_5 := by
  constructor
  · exact ⟨segCheck_08_5_0, trivial⟩
  · decide +kernel

theorem goodP_08_6 : goodB 8 (childList07[6]'(by decide)) = true := by decide +kernel
theorem parentOK_08_6 : SingleParentOK 8 childList08 (childList07[6]'(by decide)) segs_08_6 := by
  constructor
  · exact ⟨segCheck_08_6_0, trivial⟩
  · decide +kernel

theorem goodP_08_7 : goodB 8 (childList07[7]'(by decide)) = true := by decide +kernel
theorem parentOK_08_7 : SingleParentOK 8 childList08 (childList07[7]'(by decide)) segs_08_7 := by
  constructor
  · exact ⟨segCheck_08_7_0, trivial⟩
  · decide +kernel

theorem goodP_08_8 : goodB 8 (childList07[8]'(by decide)) = true := by decide +kernel
theorem parentOK_08_8 : SingleParentOK 8 childList08 (childList07[8]'(by decide)) segs_08_8 := by
  constructor
  · exact ⟨segCheck_08_8_0, trivial⟩
  · decide +kernel

theorem goodP_08_9 : goodB 8 (childList07[9]'(by decide)) = true := by decide +kernel
theorem parentOK_08_9 : SingleParentOK 8 childList08 (childList07[9]'(by decide)) segs_08_9 := by
  constructor
  · exact ⟨segCheck_08_9_0, segCheck_08_9_1, trivial⟩
  · decide +kernel

theorem goodP_08_10 : goodB 8 (childList07[10]'(by decide)) = true := by decide +kernel
theorem parentOK_08_10 : SingleParentOK 8 childList08 (childList07[10]'(by decide)) segs_08_10 := by
  constructor
  · exact ⟨segCheck_08_10_0, trivial⟩
  · decide +kernel

theorem goodP_08_11 : goodB 8 (childList07[11]'(by decide)) = true := by decide +kernel
theorem parentOK_08_11 : SingleParentOK 8 childList08 (childList07[11]'(by decide)) segs_08_11 := by
  constructor
  · exact ⟨segCheck_08_11_0, segCheck_08_11_1, trivial⟩
  · decide +kernel

theorem goodP_08_12 : goodB 8 (childList07[12]'(by decide)) = true := by decide +kernel
theorem parentOK_08_12 : SingleParentOK 8 childList08 (childList07[12]'(by decide)) segs_08_12 := by
  constructor
  · exact ⟨segCheck_08_12_0, segCheck_08_12_1, segCheck_08_12_2, segCheck_08_12_3, trivial⟩
  · decide +kernel

end Erdos151.Order67.Master.Region14
