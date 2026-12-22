import order67_lean.master.SplitData02

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos151.Order67.Master.Region14

theorem segCheck_02_0_0 : segCheck 2 childList02 (childList01[0]'(by decide)) seg_02_0_0.chunks seg_02_0_0.cnt seg_02_0_0.acc = true := by decide +kernel

end Erdos151.Order67.Master.Region14
