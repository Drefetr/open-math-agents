import Order67ResidualRootWidths
import Order67ResidualDensityRootAtlas
import Order67ResidualRootPairTables

/-! Checked width cuts for one complementary nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem cut1 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[1]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[1]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [] = true := by
  decide +kernel

private theorem cut2 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[2]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [([3, 2, 2, 1], [1, 2, 0])] = true := by
  decide +kernel

private theorem cut3 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[3]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [([2, 2, 2, 2], [0, 1, 2, 3])] = true := by
  decide +kernel

private theorem cut4 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[4]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[4]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [] = true := by
  decide +kernel

private theorem cut5 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[5]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[5]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [] = true := by
  decide +kernel

private theorem cut6 :
    residualRootWidthCertificateCheck 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[6]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) 25)
      residualRootCommon56 residualRootTouching56
      [([2, 2, 2, 0], [0, 1, 2]),
      ([2, 2, 2, 1], [0, 1, 2]),
      ([2, 2, 3, 0], [0, 1, 2]),
      ([2, 3, 2, 0], [0, 2, 1]),
      ([3, 2, 2, 0], [1, 2, 0])] = true := by
  decide +kernel

theorem residual_root_cuts_12_56 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[i.val]?.getD #[]) 25) masks)
    (pairWidth : ResidualRootPairWidthBound 7 4 (atlasLevel4Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood4, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ cut1
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ cut2
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_56 _ cut6

end Erdos151.Order67
