import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_13_13 : p13.delTest 13 := by decide +kernel
theorem del_13_14 : p13.delTest 14 := by decide +kernel
theorem del_13_15 : p13.delTest 15 := by decide +kernel
theorem del_13_16 : p13.delTest 16 := by decide +kernel
theorem del_13_17 : p13.delTest 17 := by decide +kernel

#print axioms del_13_13
end Erdos151.Cap21.Limit.PositiveScreen
