import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_3_8 : p3.delTest 8 := by decide +kernel
theorem del_3_9 : p3.delTest 9 := by decide +kernel
theorem del_3_10 : p3.delTest 10 := by decide +kernel
theorem del_3_11 : p3.delTest 11 := by decide +kernel
theorem del_3_12 : p3.delTest 12 := by decide +kernel

#print axioms del_3_8
end Erdos151.Cap21.Limit.PositiveScreen
