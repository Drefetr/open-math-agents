import order67_lean.master.SplitData05

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem segCheck_05_0_0 : segCheck 5 childList05 (childList04[0]'(by decide)) seg_05_0_0.chunks seg_05_0_0.cnt seg_05_0_0.acc = true := by decide +kernel
theorem segCheck_05_1_0 : segCheck 5 childList05 (childList04[1]'(by decide)) seg_05_1_0.chunks seg_05_1_0.cnt seg_05_1_0.acc = true := by decide +kernel

end Erdos151.Order67.Master.Region14
