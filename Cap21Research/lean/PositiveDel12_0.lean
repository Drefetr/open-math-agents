import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_12_8 : p12.delTest 8 := by decide +kernel
theorem del_12_9 : p12.delTest 9 := by decide +kernel
theorem del_12_10 : p12.delTest 10 := by decide +kernel
theorem del_12_11 : p12.delTest 11 := by decide +kernel
theorem del_12_12 : p12.delTest 12 := by decide +kernel

#print axioms del_12_8
end Erdos151.Cap21.Limit.PositiveScreen
