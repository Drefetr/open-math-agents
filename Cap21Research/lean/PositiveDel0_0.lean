import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_0_8 : p0.delTest 8 := by decide +kernel
theorem del_0_9 : p0.delTest 9 := by decide +kernel
theorem del_0_10 : p0.delTest 10 := by decide +kernel
theorem del_0_11 : p0.delTest 11 := by decide +kernel
theorem del_0_12 : p0.delTest 12 := by decide +kernel

#print axioms del_0_8
end Erdos151.Cap21.Limit.PositiveScreen
