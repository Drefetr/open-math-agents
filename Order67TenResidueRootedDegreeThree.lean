import Order67TenResidueRootedNumericDegreeThree
import Order67TenResidueRootedPhysical
import Order67ResidualRootPairTables

/-! Kernel checks for degree-3 minimum roots in the tight twelve-vertex residue. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem coverAtlasThree : SideAtlas 3 3 atlasLevel3Rows allAtlasThree := by
  intro G hTri _
  obtain ⟨Q, hQ, ⟨f⟩⟩ := atlasEightCover3 G hTri
  change Q ∈ atlasGraphList (n := 3) (m := 3) atlasLevel3Rows at hQ
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hQ
  exact ⟨i, (by fin_cases i <;> decide), ⟨f⟩⟩

theorem checked_degree_three :
    CheckedRootPair 8 3 410 3 atlasLevel8Rows atlasLevel3Rows residualAtlasGood8 allAtlasThree := by
  intro i j hi hj masks
  dsimp only
  intro model pairWidth exactCost
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex
  all_goals simp only [hIndex] at model pairWidth exactCost ⊢
  all_goals first
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_211 (check211 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_215 (check215 j hj)
    | exact checkPair_sound model pairWidth exactCost residual_root_pair_tables_243 (check243 j hj)

end Erdos151.Order67.TenResidueRooted
