import Order67ResidualRootWidths
import Order67ResidualDensityRootAtlas
import Order67ResidualRootPairTables

/-! Checked width cuts for one complementary nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cut15_215_31stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[31]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[31]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 3, 2, 2], [5, 0, 2]),
      ([3, 3, 3, 3, 2, 3], [0, 2, 5]),
      ([3, 3, 3, 3, 2, 4], [4, 1, 3]),
      ([3, 3, 3, 3, 3, 2], [5, 0, 2]),
      ([3, 3, 3, 3, 3, 3], [0, 2, 5]),
      ([3, 3, 3, 3, 4, 2], [5, 0, 2]),
      ([3, 3, 3, 4, 2, 2], [5, 0, 2]),
      ([3, 3, 3, 4, 2, 3], [0, 2, 5]),
      ([3, 3, 3, 4, 3, 2], [5, 0, 2]),
      ([3, 3, 3, 5, 2, 2], [5, 0, 2]),
      ([3, 3, 4, 3, 2, 2], [5, 2, 0]),
      ([3, 3, 4, 3, 2, 3], [4, 1, 3]),
      ([3, 3, 4, 3, 3, 2], [5, 2, 0]),
      ([3, 3, 4, 4, 2, 2], [5, 2, 0]),
      ([3, 3, 5, 3, 2, 2], [2, 5, 0]),
      ([3, 4, 3, 3, 2, 2], [5, 0, 2]),
      ([3, 4, 3, 3, 2, 3], [0, 2, 5]),
      ([3, 4, 3, 3, 3, 2], [5, 0, 2]),
      ([3, 4, 3, 4, 2, 2], [5, 0, 2]),
      ([3, 4, 4, 3, 2, 2], [5, 2, 0]),
      ([3, 5, 3, 3, 2, 2], [5, 0, 2]),
      ([4, 3, 3, 3, 2, 2], [5, 0, 2]),
      ([4, 3, 3, 3, 2, 3], [4, 1, 3]),
      ([4, 3, 3, 3, 3, 2], [5, 0, 2]),
      ([4, 3, 3, 4, 2, 2], [5, 0, 2]),
      ([4, 3, 4, 3, 2, 2], [4, 1, 3]),
      ([4, 4, 3, 3, 2, 2], [5, 0, 2]),
      ([5, 3, 3, 3, 2, 2], [0, 5, 2])] = true := by
  decide +kernel

end Erdos151.Order67
