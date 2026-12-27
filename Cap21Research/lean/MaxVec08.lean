import MaxVectors

namespace Erdos151.Cap21.Limit.MaxScreen
set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem vectors32 : p32.vectors := by decide +kernel
theorem vectors33 : p33.vectors := by decide +kernel
theorem vectors34 : p34.vectors := by decide +kernel
theorem vectors35 : p35.vectors := by decide +kernel

#print axioms vectors32
end Erdos151.Cap21.Limit.MaxScreen
