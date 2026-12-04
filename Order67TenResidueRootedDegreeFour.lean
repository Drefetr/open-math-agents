import Order67TenResidueRootedNumericDegreeFour
import Order67TenResidueRootedPhysical
import Order67ResidualRootPairTables

/-! Kernel checks for degree-4 minimum roots in the tight twelve-vertex residue. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem checked_degree_four :
    CheckedRootPair 7 4 107 7 atlasLevel7Rows atlasLevel4Rows residualAtlasGood7 residualAtlasGood4 := by
  intro i j hi hj masks
  dsimp only
  intro model pairWidth exactCost
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth exactCost ⊢
  all_goals first
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_40 (check40 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_46 (check46 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_55 (check55 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_56 (check56 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_57 (check57 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_63 (check63 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_70 (check70 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_76 (check76 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_88 (check88 j hj)

end Erdos151.Order67.TenResidueRooted
