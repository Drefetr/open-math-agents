import Order67ResidualTwelveExactAtlasTwentySevenIsoFacts06
import Order67ResidualTwelveExactAtlasTwentySevenIsoSound
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch06
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift the checked cuts through their concrete rooted isomorphisms. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S56N5

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS56N5.outside
abbrev near := KernelS56N5.near

private theorem outside_eq : atlasLevel7Rows[56]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS56N5.common KernelS56N5.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_56

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS56N5.options := width_options_check_sound IsoS56N5.widths

private theorem farChecked : KernelS56N5.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS56N5.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS56N5.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS56N5.checked

private theorem witnessMasks_eq : KernelS56N5.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS56N5.masks

private theorem width1_1_3_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [1, 1, 3, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select1_1_3_3) (accept := KernelS56N5.accept1_1_3_3)
  · intro masks
    unfold KernelS56N5.accept1_1_3_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked1_1_3_3

private theorem width1_2_2_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [1, 2, 2, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select1_2_2_3) (accept := KernelS56N5.accept1_2_2_3)
  · intro masks
    unfold KernelS56N5.accept1_2_2_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked1_2_2_3

private theorem width1_3_1_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [1, 3, 1, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select1_3_1_3) (accept := KernelS56N5.accept1_3_1_3)
  · intro masks
    unfold KernelS56N5.accept1_3_1_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked1_3_1_3

private theorem width2_1_3_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 1, 3, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select2_1_3_2) (accept := KernelS56N5.accept2_1_3_2)
  · intro masks
    unfold KernelS56N5.accept2_1_3_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked2_1_3_2

private theorem width2_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select2_2_2_2) (accept := KernelS56N5.accept2_2_2_2)
  · intro masks
    unfold KernelS56N5.accept2_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked2_2_2_2

private theorem width2_3_1_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 1, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select2_3_1_2) (accept := KernelS56N5.accept2_3_1_2)
  · intro masks
    unfold KernelS56N5.accept2_3_1_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked2_3_1_2

private theorem width3_1_3_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 1, 3, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select3_1_3_1) (accept := KernelS56N5.accept3_1_3_1)
  · intro masks
    unfold KernelS56N5.accept3_1_3_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked3_1_3_1

private theorem width3_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select3_2_2_1) (accept := KernelS56N5.accept3_2_2_1)
  · intro masks
    unfold KernelS56N5.accept3_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked3_2_2_1

private theorem width3_3_1_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 1, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N5.select3_3_1_1) (accept := KernelS56N5.accept3_3_1_1)
  · intro masks
    unfold KernelS56N5.accept3_3_1_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N5.checked3_3_1_1

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[1, 1, 3, 3], [1, 2, 2, 3], [1, 3, 1, 3], [2, 1, 3, 2], [2, 2, 2, 2], [2, 3, 1, 2], [3, 1, 3, 1], [3, 2, 2, 1], [3, 3, 1, 1]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact width1_1_3_3
  · exact width1_2_2_3
  · exact width1_3_1_3
  · exact width2_1_3_2
  · exact width2_2_2_2
  · exact width2_3_1_2
  · exact width3_1_3_1
  · exact width3_2_2_1
  · exact width3_3_1_1

end Erdos151.Order67.ResidualTwelveTwentySeven.S56N5
