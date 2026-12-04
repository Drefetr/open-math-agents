import Order67ResidualRootWidths
import Order67ResidualDensityRootAtlas
import Order67ResidualRootPairTables

/-! Checked width cuts for one complementary nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem cut9 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[9]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem cut14 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[14]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[14]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem cut15 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[15]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[15]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem cut16 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[16]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[16]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem cut18 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[18]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[18]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [([4, 3, 3, 3, 3, 2], [5, 0, 1, 2, 3, 4])] = true := by
  decide +kernel

private theorem cut19 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[19]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[19]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem cut20 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[20]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[20]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [([3, 3, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5])] = true := by
  decide +kernel

private theorem cut21 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[21]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[21]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem cut23 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[23]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[23]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [([4, 3, 3, 2, 2, 3], [3, 1, 2]),
      ([4, 3, 3, 2, 3, 2], [3, 1, 2])] = true := by
  decide +kernel

private theorem cut24 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[24]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[24]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [([3, 3, 2, 3, 2, 3], [4, 0, 5]),
      ([3, 3, 2, 3, 3, 2], [5, 0, 4]),
      ([3, 3, 3, 2, 2, 3], [4, 0, 5]),
      ([3, 3, 3, 2, 3, 2], [5, 0, 4])] = true := by
  decide +kernel

private theorem cut25 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[25]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[25]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [] = true := by
  decide +kernel

private theorem cut28 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[28]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[28]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [([4, 4, 3, 3, 2, 2], [4, 5, 0, 1, 2, 3])] = true := by
  decide +kernel

private theorem cut31 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[31]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[31]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [([3, 3, 3, 3, 2, 2], [5, 0, 2]),
      ([3, 3, 3, 3, 2, 3], [4, 1, 3]),
      ([3, 3, 3, 3, 3, 2], [5, 0, 2]),
      ([3, 3, 3, 4, 2, 2], [5, 0, 2]),
      ([3, 3, 4, 3, 2, 2], [4, 1, 3]),
      ([3, 4, 3, 3, 2, 2], [5, 0, 2]),
      ([4, 3, 3, 3, 2, 2], [4, 1, 3])] = true := by
  decide +kernel

private theorem cut32 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[32]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[32]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [([3, 3, 3, 3, 2, 3], [0, 1, 2, 3]),
      ([3, 3, 3, 3, 3, 2], [0, 1, 2, 3])] = true := by
  decide +kernel

private theorem cut33 :
    residualRootWidthCertificateCheck 8 6 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel6Rows[33]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[33]?.getD #[]) 47)
      residualRootCommon211 residualRootTouching211
      [([4, 3, 3, 3, 3, 2], [5, 0, 1, 2, 3, 4])] = true := by
  decide +kernel

theorem residual_root_cuts_15_211stronger (i : Fin 38) (hi : i.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[211]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[]) 47) masks)
    (pairWidth : ResidualRootPairWidthBound 8 6 (atlasLevel6Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut9
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut14
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut15
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut16
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut18
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut19
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut20
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut21
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut23
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut24
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut25
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut28
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut31
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut32
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_211 _ cut33

end Erdos151.Order67
