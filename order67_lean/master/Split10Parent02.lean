import order67_lean.master.Split10ChecksAll

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem goodP_10_80 : goodB 10 (childList09[80]'(by decide)) = true := by decide +kernel
theorem parentOK_10_80 : SingleParentOK 10 childList10 (childList09[80]'(by decide)) segs_10_80 := by
  constructor
  · exact ⟨segCheck_10_80_0, trivial⟩
  · decide +kernel

theorem goodP_10_81 : goodB 10 (childList09[81]'(by decide)) = true := by decide +kernel
theorem parentOK_10_81 : SingleParentOK 10 childList10 (childList09[81]'(by decide)) segs_10_81 := by
  constructor
  · exact ⟨segCheck_10_81_0, trivial⟩
  · decide +kernel

theorem goodP_10_82 : goodB 10 (childList09[82]'(by decide)) = true := by decide +kernel
theorem parentOK_10_82 : SingleParentOK 10 childList10 (childList09[82]'(by decide)) segs_10_82 := by
  constructor
  · exact ⟨segCheck_10_82_0, segCheck_10_82_1, segCheck_10_82_2, trivial⟩
  · decide +kernel

theorem goodP_10_83 : goodB 10 (childList09[83]'(by decide)) = true := by decide +kernel
theorem parentOK_10_83 : SingleParentOK 10 childList10 (childList09[83]'(by decide)) segs_10_83 := by
  constructor
  · exact ⟨segCheck_10_83_0, segCheck_10_83_1, trivial⟩
  · decide +kernel

theorem goodP_10_84 : goodB 10 (childList09[84]'(by decide)) = true := by decide +kernel
theorem parentOK_10_84 : SingleParentOK 10 childList10 (childList09[84]'(by decide)) segs_10_84 := by
  constructor
  · exact ⟨segCheck_10_84_0, segCheck_10_84_1, segCheck_10_84_2, segCheck_10_84_3, segCheck_10_84_4, segCheck_10_84_5, segCheck_10_84_6, segCheck_10_84_7, segCheck_10_84_8, trivial⟩
  · decide +kernel

theorem goodP_10_85 : goodB 10 (childList09[85]'(by decide)) = true := by decide +kernel
theorem parentOK_10_85 : SingleParentOK 10 childList10 (childList09[85]'(by decide)) segs_10_85 := by
  constructor
  · exact ⟨segCheck_10_85_0, segCheck_10_85_1, segCheck_10_85_2, segCheck_10_85_3, segCheck_10_85_4, segCheck_10_85_5, segCheck_10_85_6, segCheck_10_85_7, segCheck_10_85_8, segCheck_10_85_9, segCheck_10_85_10, segCheck_10_85_11, segCheck_10_85_12, segCheck_10_85_13, segCheck_10_85_14, segCheck_10_85_15, segCheck_10_85_16, segCheck_10_85_17, segCheck_10_85_18, segCheck_10_85_19, segCheck_10_85_20, segCheck_10_85_21, segCheck_10_85_22, segCheck_10_85_23, segCheck_10_85_24, segCheck_10_85_25, segCheck_10_85_26, segCheck_10_85_27, segCheck_10_85_28, segCheck_10_85_29, segCheck_10_85_30, segCheck_10_85_31, segCheck_10_85_32, segCheck_10_85_33, segCheck_10_85_34, segCheck_10_85_35, segCheck_10_85_36, segCheck_10_85_37, segCheck_10_85_38, segCheck_10_85_39, segCheck_10_85_40, segCheck_10_85_41, segCheck_10_85_42, segCheck_10_85_43, trivial⟩
  · decide +kernel

end Erdos151.Order67.Master.Region14
