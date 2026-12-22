import Order67G11DynamicBoxes

namespace Erdos151.Order67.G11Core.Dynamic
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem verifiedA : check 26 (first 1 4) = true := by decide +kernel
#print axioms verifiedA

end Erdos151.Order67.G11Core.Dynamic
