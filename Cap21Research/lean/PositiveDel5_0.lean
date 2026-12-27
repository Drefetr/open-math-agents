import PositiveGone

namespace Erdos151.Cap21.Limit.PositiveScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem del_5_8 : p5.delTest 8 := by decide +kernel
theorem del_5_9 : p5.delTest 9 := by decide +kernel
theorem del_5_10 : p5.delTest 10 := by decide +kernel
theorem del_5_11 : p5.delTest 11 := by decide +kernel
theorem del_5_12 : p5.delTest 12 := by decide +kernel

#print axioms del_5_8
end Erdos151.Cap21.Limit.PositiveScreen
