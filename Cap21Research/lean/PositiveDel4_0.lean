import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_4_8 : p4.delTest 8 := by decide +kernel
theorem del_4_9 : p4.delTest 9 := by decide +kernel
theorem del_4_10 : p4.delTest 10 := by decide +kernel
theorem del_4_11 : p4.delTest 11 := by decide +kernel
theorem del_4_12 : p4.delTest 12 := by decide +kernel

#print axioms del_4_8
end Erdos151.Cap21.Limit.PositiveScreen
