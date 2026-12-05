import Order67ResidualTwelveExactAtlasProfiles
import Order67ResidualTwelveExactAtlasWidth215_1_0
import Order67ResidualTwelveExactAtlasWidth215_2_0
import Order67ResidualTwelveExactAtlasWidth215_2_1
import Order67ResidualTwelveExactAtlasWidth215_2_2
import Order67ResidualTwelveExactAtlasWidth215_2_3

/-! Assemble the exact-width atlas proofs at minimum degree 3. -/
namespace Erdos151.Order67

open Finset SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem coverOutside211 (i : Fin 3) (_hi : i.val ∈ allAtlasThree) :
    ResidualTwelveExactPairCovered 8 3 (atlasLevel8Rows[211]?.getD #[])
      (atlasLevel3Rows[i.val]?.getD #[]) := by
  fin_cases i
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp

private theorem coverOutside215 (i : Fin 3) (_hi : i.val ∈ allAtlasThree) :
    ResidualTwelveExactPairCovered 8 3 (atlasLevel8Rows[215]?.getD #[])
      (atlasLevel3Rows[i.val]?.getD #[]) := by
  fin_cases i
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[4, 1, 1]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width215_1_0
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[1, 4, 0], [2, 3, 0], [3, 2, 0], [4, 1, 0]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact residual_twelve_exact_atlas_width215_2_0
    · exact residual_twelve_exact_atlas_width215_2_1
    · exact residual_twelve_exact_atlas_width215_2_2
    · exact residual_twelve_exact_atlas_width215_2_3

private theorem coverOutside243 (i : Fin 3) (_hi : i.val ∈ allAtlasThree) :
    ResidualTwelveExactPairCovered 8 3 (atlasLevel8Rows[243]?.getD #[])
      (atlasLevel3Rows[i.val]?.getD #[]) := by
  fin_cases i
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp

theorem residual_twelve_exact_atlas_degree3_covered :
    ResidualTwelveExactCutsCovered 8 3 410 3
      atlasLevel8Rows atlasLevel3Rows residualAtlasGood8 allAtlasThree := by
  intro iS iN hi hj
  change ResidualTwelveExactPairCovered 8 3 (atlasLevel8Rows[iS.val]?.getD #[])
    (atlasLevel3Rows[iN.val]?.getD #[])
  simp only [residualAtlasGood8, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex
  all_goals simp only [hIndex]
  · exact coverOutside211 iN hj
  · exact coverOutside215 iN hj
  · exact coverOutside243 iN hj

end Erdos151.Order67
