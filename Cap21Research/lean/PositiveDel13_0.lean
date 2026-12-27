import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_13_8 : p13.delTest 8 := by decide +kernel
theorem del_13_9 : p13.delTest 9 := by decide +kernel
theorem del_13_10 : p13.delTest 10 := by decide +kernel
theorem del_13_11 : p13.delTest 11 := by decide +kernel
theorem del_13_12 : p13.delTest 12 := by decide +kernel

#print axioms del_13_8
end Erdos151.Cap21.Limit.PositiveScreen
