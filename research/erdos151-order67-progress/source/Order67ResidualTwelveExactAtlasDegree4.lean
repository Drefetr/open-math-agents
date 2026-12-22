import Order67ResidualTwelveExactAtlasProfiles
import Order67ResidualTwelveExactAtlasEmptyWidths
import Order67ResidualTwelveExactAtlasWidth56_1_0
import Order67ResidualTwelveExactAtlasWidth56_2_1
import Order67ResidualTwelveExactAtlasWidth56_2_2
import Order67ResidualTwelveExactAtlasWidth56_3_0
import Order67ResidualTwelveExactAtlasWidth56_3_1
import Order67ResidualTwelveExactAtlasWidth56_3_2
import Order67ResidualTwelveExactAtlasWidth56_3_3
import Order67ResidualTwelveExactAtlasWidth56_4_0
import Order67ResidualTwelveExactAtlasWidth56_4_1
import Order67ResidualTwelveExactAtlasWidth56_4_2
import Order67ResidualTwelveExactAtlasWidth56_4_3
import Order67ResidualTwelveExactAtlasWidth56_6_4
import Order67ResidualTwelveExactAtlasWidth56_6_7
import Order67ResidualTwelveExactAtlasWidth56_6_8
import Order67ResidualTwelveExactAtlasWidth76_3_0

/-! Assemble the exact-width atlas proofs at minimum degree 4. -/
namespace Erdos151.Order67

open Finset SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem coverOutside40 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[40]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp

private theorem coverOutside46 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[46]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp

private theorem coverOutside55 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[55]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp

private theorem coverOutside56 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[56]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[3, 3, 2, 2]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width56_1_0
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[3, 2, 2, 2], [3, 2, 3, 1], [3, 3, 2, 1], [4, 2, 2, 1]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact residual_twelve_exact_atlas_width56_2_0
    · exact residual_twelve_exact_atlas_width56_2_1
    · exact residual_twelve_exact_atlas_width56_2_2
    · exact residual_twelve_exact_atlas_width56_2_3
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 3], [2, 2, 3, 2], [2, 3, 2, 2], [3, 2, 2, 2]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact residual_twelve_exact_atlas_width56_3_0
    · exact residual_twelve_exact_atlas_width56_3_1
    · exact residual_twelve_exact_atlas_width56_3_2
    · exact residual_twelve_exact_atlas_width56_3_3
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 2], [2, 3, 1, 2], [3, 2, 2, 1], [3, 3, 1, 1]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact residual_twelve_exact_atlas_width56_4_0
    · exact residual_twelve_exact_atlas_width56_4_1
    · exact residual_twelve_exact_atlas_width56_4_2
    · exact residual_twelve_exact_atlas_width56_4_3
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 2], [2, 2, 3, 1], [2, 2, 4, 0], [2, 3, 2, 1], [2, 3, 3, 0], [2, 4, 2, 0], [3, 2, 2, 1], [3, 2, 3, 0], [3, 3, 2, 0], [4, 2, 2, 0]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact residual_twelve_exact_atlas_width56_6_0
    · exact residual_twelve_exact_atlas_width56_6_1
    · exact residual_twelve_exact_atlas_width56_6_2
    · exact residual_twelve_exact_atlas_width56_6_3
    · exact residual_twelve_exact_atlas_width56_6_4
    · exact residual_twelve_exact_atlas_width56_6_5
    · exact residual_twelve_exact_atlas_width56_6_6
    · exact residual_twelve_exact_atlas_width56_6_7
    · exact residual_twelve_exact_atlas_width56_6_8
    · exact residual_twelve_exact_atlas_width56_6_9

private theorem coverOutside57 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[57]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 0]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width57_6_0

private theorem coverOutside63 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[63]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[3, 2, 2, 1]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width63_2_0
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 2]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width63_3_0
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 1], [2, 2, 3, 0], [2, 3, 2, 0], [3, 2, 2, 0]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact residual_twelve_exact_atlas_width63_6_0
    · exact residual_twelve_exact_atlas_width63_6_1
    · exact residual_twelve_exact_atlas_width63_6_2
    · exact residual_twelve_exact_atlas_width63_6_3

private theorem coverOutside70 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[70]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 0]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width70_6_0

private theorem coverOutside76 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[76]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[3, 2, 2, 1]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width76_2_0
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 2]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width76_3_0
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 1], [2, 2, 3, 0], [2, 3, 2, 0], [3, 2, 2, 0]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact residual_twelve_exact_atlas_width76_6_0
    · exact residual_twelve_exact_atlas_width76_6_1
    · exact residual_twelve_exact_atlas_width76_6_2
    · exact residual_twelve_exact_atlas_width76_6_3

private theorem coverOutside88 (i : Fin 7) (hi : i.val ∈ residualAtlasGood4) :
    ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[88]?.getD #[])
      (atlasLevel4Rows[i.val]?.getD #[]) := by
  fin_cases i
  · simp [residualAtlasGood4] at hi
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := []) (by decide +kernel)
    simp
  · apply residual_twelve_exact_pair_of_profiles (profiles := [[2, 2, 2, 0]]) (by decide +kernel)
    intro w h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst w
    exact residual_twelve_exact_atlas_width88_6_0

theorem residual_twelve_exact_atlas_degree4_covered :
    ResidualTwelveExactCutsCovered 7 4 107 7
      atlasLevel7Rows atlasLevel4Rows residualAtlasGood7 residualAtlasGood4 := by
  intro iS iN hi hj
  change ResidualTwelveExactPairCovered 7 4 (atlasLevel7Rows[iS.val]?.getD #[])
    (atlasLevel4Rows[iN.val]?.getD #[])
  simp only [residualAtlasGood7, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex | hIndex
  all_goals simp only [hIndex]
  · exact coverOutside40 iN hj
  · exact coverOutside46 iN hj
  · exact coverOutside55 iN hj
  · exact coverOutside56 iN hj
  · exact coverOutside57 iN hj
  · exact coverOutside63 iN hj
  · exact coverOutside70 iN hj
  · exact coverOutside76 iN hj
  · exact coverOutside88 iN hj

end Erdos151.Order67
