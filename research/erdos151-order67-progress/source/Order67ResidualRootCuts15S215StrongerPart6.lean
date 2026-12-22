import Order67ResidualRootWidths
import Order67ResidualDensityRootAtlas
import Order67ResidualRootPairTables

/-! Checked width cuts for one complementary nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cut15_215_32stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[32]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[32]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 3, 2, 3], [0, 2, 3]),
      ([3, 3, 3, 3, 2, 4], [0, 2, 3]),
      ([3, 3, 3, 3, 3, 2], [0, 2, 3]),
      ([3, 3, 3, 3, 3, 3], [0, 2, 3]),
      ([3, 3, 3, 3, 4, 2], [0, 2, 3]),
      ([3, 3, 3, 4, 2, 3], [4, 0, 1, 2, 5]),
      ([3, 3, 3, 4, 3, 2], [5, 0, 1, 2, 4]),
      ([3, 3, 4, 3, 2, 3], [4, 0, 1, 3, 5]),
      ([3, 3, 4, 3, 3, 2], [5, 0, 1, 3, 4]),
      ([3, 4, 3, 3, 2, 3], [0, 2, 3]),
      ([3, 4, 3, 3, 3, 2], [0, 2, 3]),
      ([4, 3, 3, 3, 2, 3], [1, 2, 3]),
      ([4, 3, 3, 3, 3, 2], [1, 2, 3])] = true := by
  decide +kernel

theorem cut15_215_33stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[33]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[33]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([4, 3, 3, 3, 3, 2], [5, 0, 1, 2]),
      ([4, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5]),
      ([4, 3, 3, 3, 4, 2], [5, 0, 1, 2]),
      ([4, 3, 3, 4, 3, 2], [5, 0, 1, 2]),
      ([4, 3, 4, 3, 3, 2], [5, 0, 2, 1, 3, 4]),
      ([4, 4, 3, 3, 3, 2], [5, 0, 1, 2, 3, 4]),
      ([5, 3, 3, 3, 3, 2], [0, 5, 1, 2])] = true := by
  decide +kernel

end Erdos151.Order67
