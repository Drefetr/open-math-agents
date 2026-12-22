import Order67ResidualRootCuts15S215StrongerPart1
import Order67ResidualRootCuts15S215StrongerPart2
import Order67ResidualRootCuts15S215StrongerPart3
import Order67ResidualRootCuts15S215StrongerPart4
import Order67ResidualRootCuts15S215StrongerPart5
import Order67ResidualRootCuts15S215StrongerPart6
import Order67ResidualRootWidths
import Order67ResidualDensityRootAtlas
import Order67ResidualRootPairTables

/-! Checked width cuts for one complementary nonneighbor atlas graph. -/
namespace Erdos151.Order67

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem residual_root_cuts_15_215stronger (i : Fin 38) (hi : i.val ∈ residualAtlasGood6)
    {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[])
      (residualRootEdgeBudget 8 6 (atlasLevel8Rows[215]?.getD #[]) (atlasLevel6Rows[i.val]?.getD #[]) 47) masks)
    (pairWidth : ResidualRootPairWidthBound 8 6 (atlasLevel6Rows[i.val]?.getD #[]) masks) : False := by
  simp only [residualAtlasGood6, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_9stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_14stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_15stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_16stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_18stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_19stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_20stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_21stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_23stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_24stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_25stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_28stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_31stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_32stronger
  · exact residual_root_width_certificate_excludes model pairWidth residual_root_pair_tables_215 _ cut15_215_33stronger

end Erdos151.Order67
