import Order67ResidualTwelveExactAtlasTwentySevenIsoFacts07
import Order67ResidualTwelveExactAtlasTwentySevenIsoSound
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch07
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift the checked cuts through their concrete rooted isomorphisms. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S56N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS56N6.outside
abbrev near := KernelS56N6.near

private theorem outside_eq : atlasLevel7Rows[56]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS56N6.common KernelS56N6.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_56

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS56N6.options := width_options_check_sound IsoS56N6.widths

private theorem farChecked : KernelS56N6.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS56N6.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS56N6.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS56N6.checked

private theorem witnessMasks_eq : KernelS56N6.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS56N6.masks

private theorem width2_2_2_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_2_2_3) (accept := KernelS56N6.accept2_2_2_3)
  · intro masks
    unfold KernelS56N6.accept2_2_2_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_2_2_3

private theorem width2_2_3_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 3, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_2_3_2) (accept := KernelS56N6.accept2_2_3_2)
  · intro masks
    unfold KernelS56N6.accept2_2_3_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_2_3_2

private theorem width2_2_4_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 4, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_2_4_1) (accept := KernelS56N6.accept2_2_4_1)
  · intro masks
    unfold KernelS56N6.accept2_2_4_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_2_4_1

private theorem width2_2_5_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 5, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_2_5_0) (accept := KernelS56N6.accept2_2_5_0)
  · intro masks
    unfold KernelS56N6.accept2_2_5_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_2_5_0

private theorem width2_3_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_3_2_2) (accept := KernelS56N6.accept2_3_2_2)
  · intro masks
    unfold KernelS56N6.accept2_3_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_3_2_2

private theorem width2_3_3_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 3, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_3_3_1) (accept := KernelS56N6.accept2_3_3_1)
  · intro masks
    unfold KernelS56N6.accept2_3_3_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_3_3_1

private theorem width2_3_4_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 4, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_3_4_0) (accept := KernelS56N6.accept2_3_4_0)
  · intro masks
    unfold KernelS56N6.accept2_3_4_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_3_4_0

private theorem width2_4_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 4, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_4_2_1) (accept := KernelS56N6.accept2_4_2_1)
  · intro masks
    unfold KernelS56N6.accept2_4_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_4_2_1

private theorem width2_4_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 4, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_4_3_0) (accept := KernelS56N6.accept2_4_3_0)
  · intro masks
    unfold KernelS56N6.accept2_4_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_4_3_0

private theorem width2_5_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 5, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select2_5_2_0) (accept := KernelS56N6.accept2_5_2_0)
  · intro masks
    unfold KernelS56N6.accept2_5_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked2_5_2_0

private theorem width3_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select3_2_2_2) (accept := KernelS56N6.accept3_2_2_2)
  · intro masks
    unfold KernelS56N6.accept3_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked3_2_2_2

private theorem width3_2_3_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 3, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select3_2_3_1) (accept := KernelS56N6.accept3_2_3_1)
  · intro masks
    unfold KernelS56N6.accept3_2_3_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked3_2_3_1

private theorem width3_2_4_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 4, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select3_2_4_0) (accept := KernelS56N6.accept3_2_4_0)
  · intro masks
    unfold KernelS56N6.accept3_2_4_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked3_2_4_0

private theorem width3_3_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select3_3_2_1) (accept := KernelS56N6.accept3_3_2_1)
  · intro masks
    unfold KernelS56N6.accept3_3_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked3_3_2_1

private theorem width3_3_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select3_3_3_0) (accept := KernelS56N6.accept3_3_3_0)
  · intro masks
    unfold KernelS56N6.accept3_3_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked3_3_3_0

private theorem width3_4_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 4, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select3_4_2_0) (accept := KernelS56N6.accept3_4_2_0)
  · intro masks
    unfold KernelS56N6.accept3_4_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked3_4_2_0

private theorem width4_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [4, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select4_2_2_1) (accept := KernelS56N6.accept4_2_2_1)
  · intro masks
    unfold KernelS56N6.accept4_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked4_2_2_1

private theorem width4_2_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [4, 2, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select4_2_3_0) (accept := KernelS56N6.accept4_2_3_0)
  · intro masks
    unfold KernelS56N6.accept4_2_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked4_2_3_0

private theorem width4_3_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [4, 3, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select4_3_2_0) (accept := KernelS56N6.accept4_3_2_0)
  · intro masks
    unfold KernelS56N6.accept4_3_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked4_3_2_0

private theorem width5_2_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [5, 2, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N6.select5_2_2_0) (accept := KernelS56N6.accept5_2_2_0)
  · intro masks
    unfold KernelS56N6.accept5_2_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N6.checked5_2_2_0

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 3], [2, 2, 3, 2], [2, 2, 4, 1], [2, 2, 5, 0], [2, 3, 2, 2], [2, 3, 3, 1], [2, 3, 4, 0], [2, 4, 2, 1], [2, 4, 3, 0], [2, 5, 2, 0], [3, 2, 2, 2], [3, 2, 3, 1], [3, 2, 4, 0], [3, 3, 2, 1], [3, 3, 3, 0], [3, 4, 2, 0], [4, 2, 2, 1], [4, 2, 3, 0], [4, 3, 2, 0], [5, 2, 2, 0]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact width2_2_2_3
  · exact width2_2_3_2
  · exact width2_2_4_1
  · exact width2_2_5_0
  · exact width2_3_2_2
  · exact width2_3_3_1
  · exact width2_3_4_0
  · exact width2_4_2_1
  · exact width2_4_3_0
  · exact width2_5_2_0
  · exact width3_2_2_2
  · exact width3_2_3_1
  · exact width3_2_4_0
  · exact width3_3_2_1
  · exact width3_3_3_0
  · exact width3_4_2_0
  · exact width4_2_2_1
  · exact width4_2_3_0
  · exact width4_3_2_0
  · exact width5_2_2_0

end Erdos151.Order67.ResidualTwelveTwentySeven.S56N6
