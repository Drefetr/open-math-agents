import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_10_18 : p10.delTest 18 := by decide +kernel
theorem del_10_19 : p10.delTest 19 := by decide +kernel
theorem del_10_20 : p10.delTest 20 := by decide +kernel
theorem del_10_21 : p10.delTest 21 := by decide +kernel

#print axioms del_10_18
end Erdos151.Cap21.Limit.PositiveScreen
