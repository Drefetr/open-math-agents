import Order67ResidualTwelveExactAtlasTwentySevenIsoFacts10
import Order67ResidualTwelveExactAtlasTwentySevenIsoSound
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch10
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift the checked cuts through their concrete rooted isomorphisms. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S76N4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS76N4.outside
abbrev near := KernelS76N4.near

private theorem outside_eq : atlasLevel7Rows[76]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS76N4.common KernelS76N4.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_76

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS76N4.options := width_options_check_sound IsoS76N4.widths

private theorem farChecked : KernelS76N4.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS76N4.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS76N4.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS76N4.checked

private theorem witnessMasks_eq : KernelS76N4.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS76N4.masks

private theorem width2_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N4.select2_2_2_2) (accept := KernelS76N4.accept2_2_2_2)
  · intro masks
    unfold KernelS76N4.accept2_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N4.checked2_2_2_2

private theorem width2_3_1_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 1, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N4.select2_3_1_2) (accept := KernelS76N4.accept2_3_1_2)
  · intro masks
    unfold KernelS76N4.accept2_3_1_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N4.checked2_3_1_2

private theorem width3_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N4.select3_2_2_1) (accept := KernelS76N4.accept3_2_2_1)
  · intro masks
    unfold KernelS76N4.accept3_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N4.checked3_2_2_1

private theorem width3_3_1_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 1, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N4.select3_3_1_1) (accept := KernelS76N4.accept3_3_1_1)
  · intro masks
    unfold KernelS76N4.accept3_3_1_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N4.checked3_3_1_1

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 2], [2, 3, 1, 2], [3, 2, 2, 1], [3, 3, 1, 1]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact width2_2_2_2
  · exact width2_3_1_2
  · exact width3_2_2_1
  · exact width3_3_1_1

end Erdos151.Order67.ResidualTwelveTwentySeven.S76N4

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S76N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS76N6.outside
abbrev near := KernelS76N6.near

private theorem outside_eq : atlasLevel7Rows[76]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS76N6.common KernelS76N6.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_76

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS76N6.options := width_options_check_sound IsoS76N6.widths

private theorem farChecked : KernelS76N6.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS76N6.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS76N6.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS76N6.checked

private theorem witnessMasks_eq : KernelS76N6.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS76N6.masks

private theorem width2_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select2_2_2_2) (accept := KernelS76N6.accept2_2_2_2)
  · intro masks
    unfold KernelS76N6.accept2_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked2_2_2_2

private theorem width2_2_3_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 3, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select2_2_3_1) (accept := KernelS76N6.accept2_2_3_1)
  · intro masks
    unfold KernelS76N6.accept2_2_3_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked2_2_3_1

private theorem width2_2_4_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 4, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select2_2_4_0) (accept := KernelS76N6.accept2_2_4_0)
  · intro masks
    unfold KernelS76N6.accept2_2_4_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked2_2_4_0

private theorem width2_3_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select2_3_2_1) (accept := KernelS76N6.accept2_3_2_1)
  · intro masks
    unfold KernelS76N6.accept2_3_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked2_3_2_1

private theorem width2_3_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select2_3_3_0) (accept := KernelS76N6.accept2_3_3_0)
  · intro masks
    unfold KernelS76N6.accept2_3_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked2_3_3_0

private theorem width2_4_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 4, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select2_4_2_0) (accept := KernelS76N6.accept2_4_2_0)
  · intro masks
    unfold KernelS76N6.accept2_4_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked2_4_2_0

private theorem width3_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select3_2_2_1) (accept := KernelS76N6.accept3_2_2_1)
  · intro masks
    unfold KernelS76N6.accept3_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked3_2_2_1

private theorem width3_2_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select3_2_3_0) (accept := KernelS76N6.accept3_2_3_0)
  · intro masks
    unfold KernelS76N6.accept3_2_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked3_2_3_0

private theorem width3_3_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select3_3_2_0) (accept := KernelS76N6.accept3_3_2_0)
  · intro masks
    unfold KernelS76N6.accept3_3_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked3_3_2_0

private theorem width4_2_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [4, 2, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS76N6.select4_2_2_0) (accept := KernelS76N6.accept4_2_2_0)
  · intro masks
    unfold KernelS76N6.accept4_2_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS76N6.checked4_2_2_0

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 2], [2, 2, 3, 1], [2, 2, 4, 0], [2, 3, 2, 1], [2, 3, 3, 0], [2, 4, 2, 0], [3, 2, 2, 1], [3, 2, 3, 0], [3, 3, 2, 0], [4, 2, 2, 0]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact width2_2_2_2
  · exact width2_2_3_1
  · exact width2_2_4_0
  · exact width2_3_2_1
  · exact width2_3_3_0
  · exact width2_4_2_0
  · exact width3_2_2_1
  · exact width3_2_3_0
  · exact width3_3_2_0
  · exact width4_2_2_0

end Erdos151.Order67.ResidualTwelveTwentySeven.S76N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S88N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS88N2.outside
abbrev near := KernelS88N2.near

private theorem outside_eq : atlasLevel7Rows[88]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS88N2.common KernelS88N2.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_88

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS88N2.options := width_options_check_sound IsoS88N2.widths

private theorem farChecked : KernelS88N2.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS88N2.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS88N2.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS88N2.checked

private theorem witnessMasks_eq : KernelS88N2.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS88N2.masks

private theorem width3_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS88N2.select3_2_2_1) (accept := KernelS88N2.accept3_2_2_1)
  · intro masks
    unfold KernelS88N2.accept3_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS88N2.checked3_2_2_1

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[3, 2, 2, 1]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width3_2_2_1

end Erdos151.Order67.ResidualTwelveTwentySeven.S88N2
