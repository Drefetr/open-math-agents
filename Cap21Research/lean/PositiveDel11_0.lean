import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_11_8 : p11.delTest 8 := by decide +kernel
theorem del_11_9 : p11.delTest 9 := by decide +kernel
theorem del_11_10 : p11.delTest 10 := by decide +kernel
theorem del_11_11 : p11.delTest 11 := by decide +kernel
theorem del_11_12 : p11.delTest 12 := by decide +kernel

#print axioms del_11_8
end Erdos151.Cap21.Limit.PositiveScreen
