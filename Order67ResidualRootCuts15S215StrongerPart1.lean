import Order67ResidualRootWidths
import Order67ResidualDensityRootAtlas
import Order67ResidualRootPairTables

/-! Checked width cuts for one complementary nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cut15_215_9stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[9]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([5, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5])] = true := by
  decide +kernel

theorem cut15_215_14stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[14]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[14]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

theorem cut15_215_15stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[15]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[15]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

theorem cut15_215_16stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[16]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[16]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([4, 4, 3, 3, 3, 3], [0, 1, 2, 5])] = true := by
  decide +kernel

theorem cut15_215_18stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[18]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[18]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([4, 3, 3, 3, 3, 2], [5, 0, 2]),
      ([4, 3, 3, 3, 3, 3], [1, 3, 4]),
      ([4, 3, 3, 3, 4, 2], [5, 0, 2]),
      ([4, 3, 3, 4, 3, 2], [5, 0, 2]),
      ([4, 3, 4, 3, 3, 2], [1, 3, 4]),
      ([4, 4, 3, 3, 3, 2], [5, 0, 2]),
      ([5, 3, 3, 3, 3, 2], [0, 5, 2])] = true := by
  decide +kernel

theorem cut15_215_19stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[19]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[19]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([4, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5])] = true := by
  decide +kernel

theorem cut15_215_20stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[20]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[20]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 3, 3, 3], [0, 3, 4]),
      ([3, 3, 3, 3, 3, 4], [0, 3, 4]),
      ([3, 3, 3, 3, 4, 3], [1, 2, 5]),
      ([3, 3, 3, 4, 3, 3], [1, 2, 5]),
      ([3, 3, 4, 3, 3, 3], [0, 3, 4]),
      ([3, 4, 3, 3, 3, 3], [0, 3, 4]),
      ([4, 3, 3, 3, 3, 3], [1, 2, 5])] = true := by
  decide +kernel

theorem cut15_215_21stronger :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel6Rows[21]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[21]?.getD #[]) 47)
      residualRootCommon215 residualRootTouching215
      [([4, 4, 4, 3, 3, 2], [5, 0, 1, 2, 3, 4])] = true := by
  decide +kernel

end Erdos151.Order67
