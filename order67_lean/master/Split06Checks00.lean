import order67_lean.master.SplitData06

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem segCheck_06_0_0 : segCheck 6 childList06 (childList05[0]'(by decide)) seg_06_0_0.chunks seg_06_0_0.cnt seg_06_0_0.acc = true := by decide +kernel
theorem segCheck_06_1_0 : segCheck 6 childList06 (childList05[1]'(by decide)) seg_06_1_0.chunks seg_06_1_0.cnt seg_06_1_0.acc = true := by decide +kernel
theorem segCheck_06_2_0 : segCheck 6 childList06 (childList05[2]'(by decide)) seg_06_2_0.chunks seg_06_2_0.cnt seg_06_2_0.acc = true := by decide +kernel
theorem segCheck_06_3_0 : segCheck 6 childList06 (childList05[3]'(by decide)) seg_06_3_0.chunks seg_06_3_0.cnt seg_06_3_0.acc = true := by decide +kernel

end Erdos151.Order67.Master.Region14
