import Order67RootCoverageGroup398ResidueData

/-! The root terminal fails after the saturated outside vertex loses grade ten. -/
namespace Erdos151.Order67.RootCoverageGroup398

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem residue_root_raw : packedGradeRawCheck residueReduced 13 10 = true := by
  decide +kernel

end Erdos151.Order67.RootCoverageGroup398
