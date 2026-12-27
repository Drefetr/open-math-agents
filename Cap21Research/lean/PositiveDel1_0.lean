import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_1_8 : p1.delTest 8 := by decide +kernel
theorem del_1_9 : p1.delTest 9 := by decide +kernel
theorem del_1_10 : p1.delTest 10 := by decide +kernel
theorem del_1_11 : p1.delTest 11 := by decide +kernel
theorem del_1_12 : p1.delTest 12 := by decide +kernel

#print axioms del_1_8
end Erdos151.Cap21.Limit.PositiveScreen
