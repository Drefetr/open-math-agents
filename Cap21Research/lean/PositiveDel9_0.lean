import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_9_8 : p9.delTest 8 := by decide +kernel
theorem del_9_9 : p9.delTest 9 := by decide +kernel
theorem del_9_10 : p9.delTest 10 := by decide +kernel
theorem del_9_11 : p9.delTest 11 := by decide +kernel
theorem del_9_12 : p9.delTest 12 := by decide +kernel

#print axioms del_9_8
end Erdos151.Cap21.Limit.PositiveScreen
