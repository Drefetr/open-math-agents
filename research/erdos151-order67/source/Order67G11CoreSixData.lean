import Order67G11CoreSixCheck
import Order67G11CoreExcessData

/-! Replay the extra tests on the fully resolved leaves. -/
namespace Erdos151.Order67.G11Core.Excess
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem studied8 : study 0 plan8 = true := by decide +kernel
theorem studied9 : study 0 plan9 = true := by decide +kernel

#print axioms studied8
#print axioms studied9
end Erdos151.Order67.G11Core.Excess
