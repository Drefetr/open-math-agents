import Order67TenResidueBaseCore

/-! Checked base permutation certificate Paths. -/

namespace Erdos151.Order67

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem residuePathsCertificatesValid :
    residuePathsCertificates.all (fun c => decide (residueBaseCertificateValid 2569 residuePathsBaseCodes c)) = true := by
  decide +kernel

end Erdos151.Order67
