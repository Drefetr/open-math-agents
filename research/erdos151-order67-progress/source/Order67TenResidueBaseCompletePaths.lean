import Order67TenResidueBaseCore

/-! Checked exhaustion of Paths codes. -/

namespace Erdos151.Order67

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem residuePathsCodesComplete :
    (List.range 32768).filter residuePathsBaseGood = residuePathsCertificates.map Prod.fst := by
  decide +kernel

end Erdos151.Order67
