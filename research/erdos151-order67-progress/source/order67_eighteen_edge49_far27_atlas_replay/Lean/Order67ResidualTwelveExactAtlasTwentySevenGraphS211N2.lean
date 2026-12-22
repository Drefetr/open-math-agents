import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch00
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift one side-pair's exact-width certificates. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S211N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS211N2.outside
abbrev near := KernelS211N2.near

private theorem outside_eq : atlasLevel8Rows[211]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 8 outside KernelS211N2.common KernelS211N2.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_211

private theorem optionsChecked : ResidualRootWidthOptionsValid 8 outside KernelS211N2.options := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

private theorem farChecked : KernelS211N2.farPerms.all (residualRootRelabelCheck 8 outside) = true := by decide +kernel
private theorem nearChecked : KernelS211N2.nearPerms.all (residualRootRelabelCheck 3 near) = true := by decide +kernel

private def witnesses0 : Array (ResidualTwelveAtlasRow 8 3) := #[
  ⟨[1, 240, 0], .iso 127 #[0, 2, 11, 1, 10, 9, 3, 4, 8, 7, 6, 5]⟩,
  ⟨[4, 170, 0], .iso 120 #[0, 2, 11, 1, 8, 10, 9, 7, 4, 6, 3, 5]⟩,
  ⟨[4, 184, 0], .iso 137 #[0, 2, 11, 1, 10, 9, 8, 4, 5, 6, 3, 7]⟩,
  ⟨[5, 162, 0], .iso 58 #[0, 5, 9, 1, 11, 10, 8, 4, 3, 6, 2, 7]⟩,
  ⟨[5, 176, 0], .iso 101 #[0, 3, 10, 1, 11, 6, 9, 4, 5, 8, 2, 7]⟩,
  ⟨[6, 168, 0], .iso 102 #[0, 3, 10, 1, 6, 11, 8, 5, 4, 9, 2, 7]⟩,
  ⟨[6, 200, 0], .iso 129 #[0, 2, 10, 1, 9, 11, 8, 7, 3, 4, 5, 6]⟩,
  ⟨[7, 160, 0], .iso 62 #[0, 9, 5, 1, 11, 10, 6, 2, 3, 7, 4, 8]⟩,
  ⟨[12, 82, 0], .iso 75 #[0, 4, 8, 1, 7, 11, 9, 5, 10, 3, 6, 2]⟩,
  ⟨[12, 112, 0], .iso 97 #[0, 3, 11, 1, 9, 7, 8, 10, 5, 4, 6, 2]⟩,
  ⟨[12, 194, 0], .iso 78 #[0, 4, 10, 1, 9, 11, 8, 7, 2, 3, 5, 6]⟩,
  ⟨[20, 104, 0], .iso 95 #[0, 3, 11, 1, 7, 8, 9, 6, 10, 4, 5, 2]⟩,
  ⟨[21, 160, 0], .iso 76 #[0, 6, 4, 1, 11, 7, 10, 3, 9, 5, 2, 8]⟩,
  ⟨[24, 70, 0], .iso 71 #[0, 4, 9, 1, 7, 11, 8, 6, 10, 3, 5, 2]⟩,
  ⟨[24, 100, 0], .iso 98 #[0, 3, 11, 1, 7, 8, 5, 10, 9, 4, 6, 2]⟩,
  ⟨[25, 66, 0], .iso 59 #[0, 9, 5, 1, 10, 11, 3, 6, 7, 4, 8, 2]⟩,
  ⟨[25, 96, 0], .iso 72 #[0, 7, 4, 1, 11, 8, 3, 10, 5, 9, 6, 2]⟩,
  ⟨[27, 64, 0], .iso 143 #[1, 9, 0, 2, 10, 11, 5, 8, 7, 4, 6, 3]⟩,
  ⟨[28, 66, 0], .iso 103 #[0, 10, 3, 1, 6, 11, 5, 7, 9, 4, 8, 2]⟩,
  ⟨[28, 96, 0], .iso 96 #[0, 11, 3, 1, 7, 8, 4, 6, 5, 9, 10, 2]⟩,
  ⟨[28, 160, 0], .iso 99 #[0, 11, 3, 1, 8, 7, 6, 4, 5, 9, 2, 10]⟩,
  ⟨[60, 64, 0], .iso 139 #[0, 11, 2, 1, 9, 10, 5, 7, 6, 4, 8, 3]⟩,
  ⟨[65, 176, 0], .iso 131 #[0, 2, 10, 1, 11, 9, 3, 4, 7, 6, 8, 5]⟩,
  ⟨[68, 138, 0], .iso 77 #[0, 4, 10, 1, 9, 11, 8, 6, 3, 2, 7, 5]⟩
]

private theorem witnesses0Checked :
    witnesses0.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  decide +kernel

private def witnesses := witnesses0

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  simpa only [witnesses] using witnesses0Checked

private theorem witnessMasks_eq : KernelS211N2.witnessMasks = witnesses.map (·.masks) := by decide +kernel

private theorem width1_4_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [1, 4, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS211N2.select1_4_0) (accept := KernelS211N2.accept1_4_0)
  · intro masks
    unfold KernelS211N2.accept1_4_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS211N2.checked1_4_0

private theorem width2_3_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [2, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS211N2.select2_3_0) (accept := KernelS211N2.accept2_3_0)
  · intro masks
    unfold KernelS211N2.accept2_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS211N2.checked2_3_0

private theorem width3_2_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [3, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS211N2.select3_2_0) (accept := KernelS211N2.accept3_2_0)
  · intro masks
    unfold KernelS211N2.accept3_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS211N2.checked3_2_0

private theorem width4_1_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [4, 1, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS211N2.select4_1_0) (accept := KernelS211N2.accept4_1_0)
  · intro masks
    unfold KernelS211N2.accept4_1_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS211N2.checked4_1_0

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 8 3 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[1, 4, 0], [2, 3, 0], [3, 2, 0], [4, 1, 0]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact width1_4_0
  · exact width2_3_0
  · exact width3_2_0
  · exact width4_1_0

end Erdos151.Order67.ResidualTwelveTwentySeven.S211N2
