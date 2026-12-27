import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_6_8 : p6.delTest 8 := by decide +kernel
theorem del_6_9 : p6.delTest 9 := by decide +kernel
theorem del_6_10 : p6.delTest 10 := by decide +kernel
theorem del_6_11 : p6.delTest 11 := by decide +kernel
theorem del_6_12 : p6.delTest 12 := by decide +kernel

#print axioms del_6_8
end Erdos151.Cap21.Limit.PositiveScreen
