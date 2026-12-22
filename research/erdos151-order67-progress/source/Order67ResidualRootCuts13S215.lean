import Order67ResidualRootWidths
import Order67ResidualDensityRootAtlas
import Order67ResidualRootPairTables

/-! Checked width cuts for one complementary nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem cut1 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 2, 2], [2, 0, 1]),
      ([3, 3, 2, 3], [2, 0, 1]),
      ([3, 3, 3, 2], [0, 1, 2]),
      ([3, 4, 2, 2], [2, 1, 0]),
      ([4, 3, 2, 2], [2, 0, 1])] = true := by
  decide +kernel

private theorem cut2 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [([3, 2, 3, 2], [1, 0, 2]),
      ([3, 3, 2, 2], [2, 0, 1]),
      ([4, 2, 3, 1], [1, 0, 2]),
      ([4, 3, 2, 1], [2, 0, 1])] = true := by
  decide +kernel

private theorem cut3 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [([2, 2, 3, 3], [0, 1, 2, 3]),
      ([3, 3, 2, 2], [2, 3, 0, 1])] = true := by
  decide +kernel

private theorem cut4 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem cut5 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem cut6 :
    residualRootWidthCertificateCheck 8 4 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 32)
      residualRootCommon215 residualRootTouching215
      [([2, 3, 3, 0], [0, 1, 2]),
      ([2, 3, 3, 1], [0, 1, 2]),
      ([2, 3, 4, 0], [0, 2, 1]),
      ([2, 4, 3, 0], [0, 1, 2]),
      ([3, 2, 3, 0], [1, 0, 2]),
      ([3, 2, 3, 1], [1, 0, 2]),
      ([3, 2, 4, 0], [1, 2, 0]),
      ([3, 3, 2, 0], [2, 0, 1]),
      ([3, 3, 2, 1], [2, 0, 1]),
      ([3, 3, 3, 0], [0, 1, 2]),
      ([3, 4, 2, 0], [2, 1, 0]),
      ([4, 2, 3, 0], [1, 0, 2]),
      ([4, 3, 2, 0], [2, 0, 1])] = true := by
  decide +kernel

theorem residual_root_cuts_13_215 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 4 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 32) masks)
    (pairWidth : ResidualRootPairWidthBound 8 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut6

end Erdos151.Order67
