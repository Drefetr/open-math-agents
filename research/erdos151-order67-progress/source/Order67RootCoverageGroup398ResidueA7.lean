import Order67RootCoverageGroup398ResidueData

/-! The grade-ten terminal fails at the saturated outside vertex. -/
namespace Erdos151.Order67.RootCoverageGroup398

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem residue_A7_raw : packedGradeRawCheck residueUpper 12 10 = true := by
  decide +kernel

end Erdos151.Order67.RootCoverageGroup398
