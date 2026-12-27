import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_8_8 : p8.delTest 8 := by decide +kernel
theorem del_8_9 : p8.delTest 9 := by decide +kernel
theorem del_8_10 : p8.delTest 10 := by decide +kernel
theorem del_8_11 : p8.delTest 11 := by decide +kernel
theorem del_8_12 : p8.delTest 12 := by decide +kernel

#print axioms del_8_8
end Erdos151.Cap21.Limit.PositiveScreen
