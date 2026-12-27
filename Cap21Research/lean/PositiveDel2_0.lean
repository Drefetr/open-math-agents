import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_2_8 : p2.delTest 8 := by decide +kernel
theorem del_2_9 : p2.delTest 9 := by decide +kernel
theorem del_2_10 : p2.delTest 10 := by decide +kernel
theorem del_2_11 : p2.delTest 11 := by decide +kernel
theorem del_2_12 : p2.delTest 12 := by decide +kernel

#print axioms del_2_8
end Erdos151.Cap21.Limit.PositiveScreen
