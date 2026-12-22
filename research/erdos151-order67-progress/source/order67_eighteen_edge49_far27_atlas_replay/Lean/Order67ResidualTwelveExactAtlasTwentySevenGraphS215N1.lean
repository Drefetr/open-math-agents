import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch00
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift one side-pair's exact-width certificates. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S215N1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS215N1.outside
abbrev near := KernelS215N1.near

private theorem outside_eq : atlasLevel8Rows[215]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 8 outside KernelS215N1.common KernelS215N1.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_215

private theorem optionsChecked : ResidualRootWidthOptionsValid 8 outside KernelS215N1.options := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

private theorem farChecked : KernelS215N1.farPerms.all (residualRootRelabelCheck 8 outside) = true := by decide +kernel
private theorem nearChecked : KernelS215N1.nearPerms.all (residualRootRelabelCheck 3 near) = true := by decide +kernel

private def witnesses0 : Array (ResidualTwelveAtlasRow 8 3) := #[
  ⟨[25, 66, 96], .iso 151 #[0, 5, 2, 1, 6, 9, 3, 8, 7, 10, 11, 4]⟩,
  ⟨[25, 96, 96], .iso 164 #[0, 3, 1, 2, 8, 6, 5, 9, 7, 11, 10, 4]⟩,
  ⟨[27, 64, 65], .iso 60 #[1, 9, 0, 5, 10, 7, 4, 8, 6, 3, 11, 2]⟩,
  ⟨[27, 64, 68], .iso 121 #[1, 9, 0, 2, 8, 6, 10, 5, 7, 4, 11, 3]⟩,
  ⟨[27, 64, 72], .iso 63 #[1, 9, 0, 5, 8, 6, 2, 10, 7, 4, 11, 3]⟩,
  ⟨[27, 64, 192], .iso 128 #[1, 9, 0, 2, 6, 5, 3, 7, 8, 4, 11, 10]⟩,
  ⟨[103, 128, 128], .iso 127 #[2, 10, 0, 1, 6, 5, 7, 3, 4, 8, 9, 11]⟩
]

private theorem witnesses0Checked :
    witnesses0.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  decide +kernel

private def witnesses := witnesses0

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  simpa only [witnesses] using witnesses0Checked

private theorem witnessMasks_eq : KernelS215N1.witnessMasks = witnesses.map (·.masks) := by decide +kernel

private theorem width3_2_2 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [3, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N1.select3_2_2) (accept := KernelS215N1.accept3_2_2)
  · intro masks
    unfold KernelS215N1.accept3_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N1.checked3_2_2

private theorem width4_1_2 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [4, 1, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N1.select4_1_2) (accept := KernelS215N1.accept4_1_2)
  · intro masks
    unfold KernelS215N1.accept4_1_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N1.checked4_1_2

private theorem width4_2_1 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [4, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N1.select4_2_1) (accept := KernelS215N1.accept4_2_1)
  · intro masks
    unfold KernelS215N1.accept4_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N1.checked4_2_1

private theorem width5_1_1 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [5, 1, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N1.select5_1_1) (accept := KernelS215N1.accept5_1_1)
  · intro masks
    unfold KernelS215N1.accept5_1_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N1.checked5_1_1

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 8 3 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[3, 2, 2], [4, 1, 2], [4, 2, 1], [5, 1, 1]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact width3_2_2
  · exact width4_1_2
  · exact width4_2_1
  · exact width5_1_1

end Erdos151.Order67.ResidualTwelveTwentySeven.S215N1
