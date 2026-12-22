import Order67ResidualTwelveExactAtlasTwentySevenIsoFacts11
import Order67ResidualTwelveExactAtlasTwentySevenIsoSound
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch11
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift the checked cuts through their concrete rooted isomorphisms. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S88N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS88N3.outside
abbrev near := KernelS88N3.near

private theorem outside_eq : atlasLevel7Rows[88]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS88N3.common KernelS88N3.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_88

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS88N3.options := width_options_check_sound IsoS88N3.widths

private theorem farChecked : KernelS88N3.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS88N3.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS88N3.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS88N3.checked

private theorem witnessMasks_eq : KernelS88N3.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS88N3.masks

private theorem width2_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS88N3.select2_2_2_2) (accept := KernelS88N3.accept2_2_2_2)
  · intro masks
    unfold KernelS88N3.accept2_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS88N3.checked2_2_2_2

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 2]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width2_2_2_2

end Erdos151.Order67.ResidualTwelveTwentySeven.S88N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S88N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS88N6.outside
abbrev near := KernelS88N6.near

private theorem outside_eq : atlasLevel7Rows[88]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS88N6.common KernelS88N6.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_88

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS88N6.options := width_options_check_sound IsoS88N6.widths

private theorem farChecked : KernelS88N6.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS88N6.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS88N6.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS88N6.checked

private theorem witnessMasks_eq : KernelS88N6.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS88N6.masks

private theorem width2_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS88N6.select2_2_2_1) (accept := KernelS88N6.accept2_2_2_1)
  · intro masks
    unfold KernelS88N6.accept2_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS88N6.checked2_2_2_1

private theorem width2_2_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS88N6.select2_2_3_0) (accept := KernelS88N6.accept2_2_3_0)
  · intro masks
    unfold KernelS88N6.accept2_2_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS88N6.checked2_2_3_0

private theorem width2_3_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS88N6.select2_3_2_0) (accept := KernelS88N6.accept2_3_2_0)
  · intro masks
    unfold KernelS88N6.accept2_3_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS88N6.checked2_3_2_0

private theorem width3_2_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS88N6.select3_2_2_0) (accept := KernelS88N6.accept3_2_2_0)
  · intro masks
    unfold KernelS88N6.accept3_2_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS88N6.checked3_2_2_0

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 1], [2, 2, 3, 0], [2, 3, 2, 0], [3, 2, 2, 0]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact width2_2_2_1
  · exact width2_2_3_0
  · exact width2_3_2_0
  · exact width3_2_2_0

end Erdos151.Order67.ResidualTwelveTwentySeven.S88N6
