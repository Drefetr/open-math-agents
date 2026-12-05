import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch00
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift one side-pair's exact-width certificates. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S215N0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS215N0.outside
abbrev near := KernelS215N0.near

private theorem outside_eq : atlasLevel8Rows[215]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 8 outside KernelS215N0.common KernelS215N0.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_215

private theorem optionsChecked : ResidualRootWidthOptionsValid 8 outside KernelS215N0.options := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

private theorem farChecked : KernelS215N0.farPerms.all (residualRootRelabelCheck 8 outside) = true := by decide +kernel
private theorem nearChecked : KernelS215N0.nearPerms.all (residualRootRelabelCheck 3 near) = true := by decide +kernel

private def witnesses0 : Array (ResidualTwelveAtlasRow 8 3) := #[

]

private theorem witnesses0Checked :
    witnesses0.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  decide +kernel

private def witnesses := witnesses0

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  simpa only [witnesses] using witnesses0Checked

private theorem witnessMasks_eq : KernelS215N0.witnessMasks = witnesses.map (·.masks) := by decide +kernel

private theorem width2_3_3 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [2, 3, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N0.select2_3_3) (accept := KernelS215N0.accept2_3_3)
  · intro masks
    unfold KernelS215N0.accept2_3_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N0.checked2_3_3

private theorem width3_2_3 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [3, 2, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N0.select3_2_3) (accept := KernelS215N0.accept3_2_3)
  · intro masks
    unfold KernelS215N0.accept3_2_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N0.checked3_2_3

private theorem width3_3_2 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [3, 3, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS215N0.select3_3_2) (accept := KernelS215N0.accept3_3_2)
  · intro masks
    unfold KernelS215N0.accept3_3_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS215N0.checked3_3_2

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 8 3 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 3, 3], [3, 2, 3], [3, 3, 2]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact width2_3_3
  · exact width3_2_3
  · exact width3_3_2

end Erdos151.Order67.ResidualTwelveTwentySeven.S215N0
