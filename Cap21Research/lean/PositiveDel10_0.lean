import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_10_8 : p10.delTest 8 := by decide +kernel
theorem del_10_9 : p10.delTest 9 := by decide +kernel
theorem del_10_10 : p10.delTest 10 := by decide +kernel
theorem del_10_11 : p10.delTest 11 := by decide +kernel
theorem del_10_12 : p10.delTest 12 := by decide +kernel

#print axioms del_10_8
end Erdos151.Cap21.Limit.PositiveScreen
