import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch01
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift one side-pair's exact-width certificates. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S215N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS215N2.outside
abbrev near := KernelS215N2.near

private theorem outside_eq : atlasLevel8Rows[215]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 8 outside KernelS215N2.common KernelS215N2.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_215

private theorem optionsChecked : ResidualRootWidthOptionsValid 8 outside KernelS215N2.options := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

private theorem farChecked : KernelS215N2.farPerms.all (residualRootRelabelCheck 8 outside) = true := by decide +kernel
private theorem nearChecked : KernelS215N2.nearPerms.all (residualRootRelabelCheck 3 near) = true := by decide +kernel

private def witnesses0 : Array (ResidualTwelveAtlasRow 8 3) := #[
  ⟨[1, 240, 1], .iso 64 #[0, 1, 10, 5, 11, 2, 4, 3, 8, 9, 6, 7]⟩,
  ⟨[1, 240, 2], .iso 128 #[0, 1, 11, 2, 9, 10, 3, 4, 8, 7, 6, 5]⟩,
  ⟨[1, 240, 4], .iso 121 #[0, 1, 11, 2, 9, 3, 10, 4, 7, 5, 8, 6]⟩,
  ⟨[1, 240, 16], .iso 63 #[0, 1, 11, 5, 9, 3, 4, 2, 10, 7, 6, 8]⟩,
  ⟨[1, 240, 64], .iso 60 #[0, 1, 11, 5, 9, 2, 4, 3, 6, 8, 10, 7]⟩,
  ⟨[1, 242, 0], .iso 126 #[0, 2, 11, 1, 10, 9, 3, 4, 8, 7, 6, 5]⟩,
  ⟨[3, 204, 0], .iso 79 #[0, 4, 11, 1, 10, 9, 6, 5, 2, 3, 7, 8]⟩,
  ⟨[5, 162, 1], .iso 10 #[0, 4, 10, 3, 11, 8, 9, 5, 2, 6, 1, 7]⟩,
  ⟨[5, 162, 2], .iso 89 #[0, 4, 6, 1, 10, 11, 8, 3, 5, 9, 2, 7]⟩,
  ⟨[5, 162, 4], .iso 135 #[0, 1, 9, 2, 10, 8, 11, 3, 5, 7, 4, 6]⟩,
  ⟨[5, 162, 8], .iso 156 #[0, 2, 5, 1, 10, 6, 9, 11, 3, 8, 4, 7]⟩,
  ⟨[5, 162, 16], .iso 155 #[0, 2, 5, 1, 9, 7, 10, 3, 11, 6, 4, 8]⟩,
  ⟨[5, 162, 32], .iso 13 #[0, 5, 8, 2, 9, 10, 7, 4, 1, 11, 3, 6]⟩,
  ⟨[5, 162, 64], .iso 159 #[0, 2, 5, 1, 9, 6, 10, 3, 4, 7, 11, 8]⟩,
  ⟨[5, 162, 128], .iso 146 #[0, 2, 6, 1, 7, 9, 8, 4, 3, 10, 5, 11]⟩,
  ⟨[5, 170, 0], .iso 82 #[0, 4, 11, 1, 10, 6, 9, 5, 3, 8, 2, 7]⟩,
  ⟨[5, 178, 0], .iso 86 #[0, 4, 11, 1, 9, 6, 10, 2, 5, 7, 3, 8]⟩,
  ⟨[5, 184, 0], .iso 83 #[0, 4, 11, 1, 9, 3, 10, 5, 6, 7, 2, 8]⟩,
  ⟨[6, 168, 1], .iso 158 #[0, 2, 5, 1, 11, 9, 10, 8, 3, 6, 4, 7]⟩,
  ⟨[6, 168, 2], .iso 141 #[0, 2, 9, 1, 5, 11, 6, 8, 4, 10, 3, 7]⟩,
  ⟨[6, 168, 4], .iso 138 #[0, 2, 10, 1, 5, 9, 11, 7, 4, 8, 3, 6]⟩,
  ⟨[6, 168, 8], .iso 92 #[0, 4, 6, 1, 5, 7, 8, 11, 2, 9, 3, 10]⟩,
  ⟨[6, 168, 16], .iso 161 #[0, 2, 5, 1, 3, 9, 10, 7, 11, 6, 4, 8]⟩,
  ⟨[6, 168, 32], .iso 93 #[0, 4, 6, 1, 2, 10, 8, 9, 3, 11, 5, 7]⟩
]

private theorem witnesses0Checked :
    witnesses0.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  decide +kernel

private def witnesses1 : Array (ResidualTwelveAtlasRow 8 3) := #[
  ⟨[6, 168, 64], .iso 162 #[0, 2, 5, 1, 4, 9, 10, 6, 3, 8, 11, 7]⟩,
  ⟨[6, 168, 128], .iso 15 #[0, 5, 7, 2, 1, 8, 6, 10, 3, 9, 4, 11]⟩,
  ⟨[6, 170, 0], .iso 57 #[0, 5, 11, 1, 4, 10, 9, 7, 3, 8, 2, 6]⟩,
  ⟨[6, 184, 0], .iso 85 #[0, 4, 11, 1, 2, 10, 9, 8, 5, 6, 3, 7]⟩,
  ⟨[6, 232, 0], .iso 87 #[0, 4, 11, 1, 2, 9, 10, 7, 3, 6, 5, 8]⟩,
  ⟨[7, 162, 0], .iso 56 #[0, 7, 6, 1, 9, 11, 5, 2, 4, 10, 3, 8]⟩,
  ⟨[7, 168, 0], .iso 31 #[0, 10, 11, 1, 9, 6, 5, 8, 3, 7, 2, 4]⟩,
  ⟨[7, 176, 0], .iso 30 #[0, 11, 10, 1, 6, 8, 7, 2, 9, 4, 3, 5]⟩,
  ⟨[7, 200, 0], .iso 45 #[0, 10, 11, 1, 9, 4, 8, 7, 3, 2, 6, 5]⟩,
  ⟨[12, 82, 1], .iso 153 #[0, 2, 5, 1, 11, 8, 10, 9, 7, 4, 6, 3]⟩,
  ⟨[12, 82, 2], .iso 14 #[0, 5, 8, 2, 4, 11, 9, 6, 10, 3, 7, 1]⟩,
  ⟨[12, 82, 4], .iso 11 #[0, 4, 10, 3, 5, 6, 11, 7, 8, 2, 9, 1]⟩,
  ⟨[12, 82, 8], .iso 140 #[0, 2, 10, 1, 5, 6, 9, 11, 8, 4, 7, 3]⟩,
  ⟨[12, 82, 16], .iso 91 #[0, 4, 6, 1, 3, 9, 10, 8, 11, 2, 7, 5]⟩,
  ⟨[12, 82, 32], .iso 163 #[0, 2, 5, 1, 3, 8, 9, 10, 6, 11, 7, 4]⟩,
  ⟨[12, 82, 64], .iso 100 #[0, 3, 8, 1, 2, 7, 10, 6, 9, 4, 11, 5]⟩,
  ⟨[12, 82, 128], .iso 154 #[0, 2, 5, 1, 4, 6, 9, 10, 8, 3, 7, 11]⟩,
  ⟨[12, 86, 0], .iso 61 #[0, 5, 11, 1, 4, 6, 10, 9, 8, 3, 7, 2]⟩,
  ⟨[12, 114, 0], .iso 80 #[0, 4, 11, 1, 2, 8, 10, 9, 6, 7, 5, 3]⟩,
  ⟨[12, 194, 1], .iso 160 #[0, 2, 5, 1, 11, 8, 9, 10, 4, 3, 7, 6]⟩,
  ⟨[12, 194, 2], .iso 145 #[0, 2, 6, 1, 3, 11, 8, 7, 4, 5, 9, 10]⟩,
  ⟨[12, 194, 4], .iso 136 #[0, 1, 9, 2, 4, 6, 11, 7, 5, 3, 10, 8]⟩,
  ⟨[12, 194, 16], .iso 157 #[0, 2, 5, 1, 4, 8, 10, 9, 11, 3, 6, 7]⟩,
  ⟨[12, 194, 64], .iso 90 #[0, 4, 6, 1, 3, 7, 10, 8, 2, 5, 11, 9]⟩
]

private theorem witnesses1Checked :
    witnesses1.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  decide +kernel

private def witnesses2 : Array (ResidualTwelveAtlasRow 8 3) := #[
  ⟨[12, 195, 0], .iso 84 #[0, 4, 11, 1, 5, 8, 9, 10, 3, 2, 7, 6]⟩,
  ⟨[12, 210, 0], .iso 81 #[0, 4, 11, 1, 2, 8, 10, 9, 7, 3, 5, 6]⟩,
  ⟨[13, 82, 0], .iso 29 #[0, 10, 11, 1, 9, 7, 8, 5, 6, 3, 4, 2]⟩,
  ⟨[13, 112, 0], .iso 44 #[0, 10, 11, 1, 8, 3, 9, 6, 4, 5, 7, 2]⟩,
  ⟨[13, 194, 0], .iso 46 #[0, 10, 11, 1, 9, 4, 8, 7, 2, 3, 5, 6]⟩,
  ⟨[25, 67, 0], .iso 55 #[0, 7, 6, 1, 11, 10, 4, 9, 5, 2, 8, 3]⟩,
  ⟨[25, 70, 0], .iso 33 #[0, 10, 11, 1, 8, 7, 9, 5, 6, 2, 4, 3]⟩,
  ⟨[25, 82, 0], .iso 52 #[0, 9, 7, 1, 8, 10, 4, 5, 11, 2, 6, 3]⟩,
  ⟨[25, 112, 0], .iso 54 #[0, 9, 10, 1, 5, 3, 4, 8, 11, 7, 6, 2]⟩,
  ⟨[25, 194, 0], .iso 43 #[0, 11, 10, 1, 5, 6, 2, 7, 8, 3, 4, 9]⟩,
  ⟨[28, 67, 0], .iso 32 #[0, 10, 11, 1, 8, 7, 9, 5, 6, 2, 4, 3]⟩
]

private theorem witnesses2Checked :
    witnesses2.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  decide +kernel

private def witnesses := witnesses0 ++ witnesses1 ++ witnesses2

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  simp only [witnesses, Array.all_append, witnesses0Checked, witnesses1Checked, witnesses2Checked, Bool.true_and]

private theorem witnessMasks_eq : KernelS215N2.witnessMasks = witnesses.map (·.masks) := by decide +kernel

private theorem width1_4_1 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [1, 4, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select1_4_1) (accept := KernelS215N2.accept1_4_1)
  · intro masks
    unfold KernelS215N2.accept1_4_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked1_4_1

private theorem width1_5_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [1, 5, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select1_5_0) (accept := KernelS215N2.accept1_5_0)
  · intro masks
    unfold KernelS215N2.accept1_5_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked1_5_0

private theorem width2_3_1 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [2, 3, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select2_3_1) (accept := KernelS215N2.accept2_3_1)
  · intro masks
    unfold KernelS215N2.accept2_3_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked2_3_1

private theorem width2_4_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [2, 4, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select2_4_0) (accept := KernelS215N2.accept2_4_0)
  · intro masks
    unfold KernelS215N2.accept2_4_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked2_4_0

private theorem width3_2_1 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [3, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select3_2_1) (accept := KernelS215N2.accept3_2_1)
  · intro masks
    unfold KernelS215N2.accept3_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked3_2_1

private theorem width3_3_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [3, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select3_3_0) (accept := KernelS215N2.accept3_3_0)
  · intro masks
    unfold KernelS215N2.accept3_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked3_3_0

private theorem width4_1_1 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [4, 1, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select4_1_1) (accept := KernelS215N2.accept4_1_1)
  · intro masks
    unfold KernelS215N2.accept4_1_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked4_1_1

private theorem width4_2_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [4, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select4_2_0) (accept := KernelS215N2.accept4_2_0)
  · intro masks
    unfold KernelS215N2.accept4_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked4_2_0

private theorem width5_1_0 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [5, 1, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N2.select5_1_0) (accept := KernelS215N2.accept5_1_0)
  · intro masks
    unfold KernelS215N2.accept5_1_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N2.checked5_1_0

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 8 3 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[1, 4, 1], [1, 5, 0], [2, 3, 1], [2, 4, 0], [3, 2, 1], [3, 3, 0], [4, 1, 1], [4, 2, 0], [5, 1, 0]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact width1_4_1
  · exact width1_5_0
  · exact width2_3_1
  · exact width2_4_0
  · exact width3_2_1
  · exact width3_3_0
  · exact width4_1_1
  · exact width4_2_0
  · exact width5_1_0

end Erdos151.Order67.ResidualTwelveTwentySeven.S215N2
