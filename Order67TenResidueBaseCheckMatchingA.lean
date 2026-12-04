import Order67TenResidueBaseCore

/-! Checked base permutation certificate MatchingA. -/

namespace Erdos151.Order67

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem residueMatchingACertificatesValid :
    residueMatchingCertificatesA.all (fun c => decide (residueBaseCertificateValid 16897 residueMatchingBaseCodes c)) = true := by
  decide +kernel

end Erdos151.Order67
