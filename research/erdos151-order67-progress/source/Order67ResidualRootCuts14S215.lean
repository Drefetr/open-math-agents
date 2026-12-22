import Order67ResidualRootWidths
import Order67ResidualDensityRootAtlas
import Order67ResidualRootPairTables

/-! Checked width cuts for one complementary nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem cut3 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[3]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[3]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem cut4 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[4]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[4]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [([4, 3, 3, 2, 2], [4, 0, 1])] = true := by
  decide +kernel

private theorem cut5 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[5]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[5]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem cut7 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[7]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[7]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 3, 2], [0, 2, 3])] = true := by
  decide +kernel

private theorem cut8 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[8]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[8]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 2, 3, 2], [4, 0, 1]),
      ([3, 3, 3, 2, 2], [4, 0, 1])] = true := by
  decide +kernel

private theorem cut9 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[9]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[9]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem cut10 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[10]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[10]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [([3, 3, 3, 2, 2], [0, 1, 2]),
      ([4, 3, 3, 2, 1], [3, 1, 2])] = true := by
  decide +kernel

private theorem cut11 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[11]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[11]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

private theorem cut13 :
    residualRootWidthCertificateCheck 8 5 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel5Rows[13]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[13]?.getD #[]) 38)
      residualRootCommon215 residualRootTouching215
      [] = true := by
  decide +kernel

theorem residual_root_cuts_14_215 (i : Fin 14) (hi : i.val ∈ residualAtlasGood5)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 5 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel5Rows[i.val]?.getD #[]) 38) masks)
    (pairWidth : ResidualRootPairWidthBound 8 5 (atlasLevel5Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood5, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut3
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut4
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut5
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut7
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut8
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut9
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut10
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut11
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut13

end Erdos151.Order67
