import Order67TenResidueBaseCore

/-! Checked exhaustion of Matching codes. -/

namespace Erdos151.Order67

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem residueMatchingCodesComplete :
    (List.range 32768).filter residueMatchingBaseGood = residueMatchingCertificates.map Prod.fst := by
  decide +kernel

end Erdos151.Order67
