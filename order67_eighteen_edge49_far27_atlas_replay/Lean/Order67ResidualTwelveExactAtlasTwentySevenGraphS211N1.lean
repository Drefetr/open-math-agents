import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch00
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift one side-pair's exact-width certificates. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S211N1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS211N1.outside
abbrev near := KernelS211N1.near

private theorem outside_eq : atlasLevel8Rows[211]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 8 outside KernelS211N1.common KernelS211N1.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_211

private theorem optionsChecked : ResidualRootWidthOptionsValid 8 outside KernelS211N1.options := by
  unfold ResidualRootWidthOptionsValid
  decide +kernel

private theorem farChecked : KernelS211N1.farPerms.all (residualRootRelabelCheck 8 outside) = true := by decide +kernel
private theorem nearChecked : KernelS211N1.nearPerms.all (residualRootRelabelCheck 3 near) = true := by decide +kernel

private def witnesses0 : Array (ResidualTwelveAtlasRow 8 3) := #[
  ⟨[27, 64, 64], .iso 143 #[0, 6, 1, 2, 10, 11, 5, 8, 7, 4, 9, 3]⟩,
  ⟨[60, 64, 64], .iso 139 #[2, 8, 0, 1, 4, 5, 10, 7, 6, 9, 11, 3]⟩,
  ⟨[60, 64, 128], .iso 130 #[0, 9, 1, 2, 7, 8, 5, 6, 4, 3, 11, 10]⟩,
  ⟨[86, 8, 8], .iso 120 #[2, 9, 0, 1, 8, 10, 7, 11, 6, 4, 5, 3]⟩,
  ⟨[108, 16, 16], .iso 137 #[2, 8, 0, 1, 5, 10, 9, 7, 11, 4, 6, 3]⟩,
  ⟨[204, 2, 2], .iso 126 #[2, 10, 0, 1, 9, 11, 8, 7, 3, 4, 5, 6]⟩
]

private theorem witnesses0Checked :
    witnesses0.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  decide +kernel

private def witnesses := witnesses0

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 8 3 outside near eighteenEdge49Far27Labels) = true := by
  simpa only [witnesses] using witnesses0Checked

private theorem witnessMasks_eq : KernelS211N1.witnessMasks = witnesses.map (·.masks) := by decide +kernel

private theorem width4_1_1 :
    ResidualTwelveTwentySevenProfileCovered 8 3 outside near [4, 1, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 3) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS211N1.select4_1_1) (accept := KernelS211N1.accept4_1_1)
  · intro masks
    unfold KernelS211N1.accept4_1_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS211N1.checked4_1_1

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 8 3 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[4, 1, 1]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width4_1_1

end Erdos151.Order67.ResidualTwelveTwentySeven.S211N1
