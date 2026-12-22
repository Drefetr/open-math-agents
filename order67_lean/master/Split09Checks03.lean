import order67_lean.master.SplitData09

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem segCheck_09_24_12 : segCheck 9 childList09 (childList08[24]'(by decide)) seg_09_24_12.chunks seg_09_24_12.cnt seg_09_24_12.acc = true := by decide +kernel
theorem segCheck_09_24_13 : segCheck 9 childList09 (childList08[24]'(by decide)) seg_09_24_13.chunks seg_09_24_13.cnt seg_09_24_13.acc = true := by decide +kernel

end Erdos151.Order67.Master.Region14
