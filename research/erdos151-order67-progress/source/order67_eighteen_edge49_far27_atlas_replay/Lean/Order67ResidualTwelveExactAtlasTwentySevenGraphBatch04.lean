import Order67ResidualTwelveExactAtlasTwentySevenIsoFacts04
import Order67ResidualTwelveExactAtlasTwentySevenIsoSound
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch04
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift the checked cuts through their concrete rooted isomorphisms. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S56N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS56N3.outside
abbrev near := KernelS56N3.near

private theorem outside_eq : atlasLevel7Rows[56]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS56N3.common KernelS56N3.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_56

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS56N3.options := width_options_check_sound IsoS56N3.widths

private theorem farChecked : KernelS56N3.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS56N3.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS56N3.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS56N3.checked

private theorem witnessMasks_eq : KernelS56N3.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS56N3.masks

private theorem width2_2_2_4 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 4] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select2_2_2_4) (accept := KernelS56N3.accept2_2_2_4)
  · intro masks
    unfold KernelS56N3.accept2_2_2_4 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked2_2_2_4

private theorem width2_2_3_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 3, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select2_2_3_3) (accept := KernelS56N3.accept2_2_3_3)
  · intro masks
    unfold KernelS56N3.accept2_2_3_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked2_2_3_3

private theorem width2_2_4_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 4, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select2_2_4_2) (accept := KernelS56N3.accept2_2_4_2)
  · intro masks
    unfold KernelS56N3.accept2_2_4_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked2_2_4_2

private theorem width2_3_2_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 2, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select2_3_2_3) (accept := KernelS56N3.accept2_3_2_3)
  · intro masks
    unfold KernelS56N3.accept2_3_2_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked2_3_2_3

private theorem width2_3_3_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 3, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select2_3_3_2) (accept := KernelS56N3.accept2_3_3_2)
  · intro masks
    unfold KernelS56N3.accept2_3_3_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked2_3_3_2

private theorem width2_4_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 4, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select2_4_2_2) (accept := KernelS56N3.accept2_4_2_2)
  · intro masks
    unfold KernelS56N3.accept2_4_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked2_4_2_2

private theorem width3_2_2_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select3_2_2_3) (accept := KernelS56N3.accept3_2_2_3)
  · intro masks
    unfold KernelS56N3.accept3_2_2_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked3_2_2_3

private theorem width3_2_3_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 3, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select3_2_3_2) (accept := KernelS56N3.accept3_2_3_2)
  · intro masks
    unfold KernelS56N3.accept3_2_3_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked3_2_3_2

private theorem width3_3_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select3_3_2_2) (accept := KernelS56N3.accept3_3_2_2)
  · intro masks
    unfold KernelS56N3.accept3_3_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked3_3_2_2

private theorem width4_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [4, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N3.select4_2_2_2) (accept := KernelS56N3.accept4_2_2_2)
  · intro masks
    unfold KernelS56N3.accept4_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N3.checked4_2_2_2

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 4], [2, 2, 3, 3], [2, 2, 4, 2], [2, 3, 2, 3], [2, 3, 3, 2], [2, 4, 2, 2], [3, 2, 2, 3], [3, 2, 3, 2], [3, 3, 2, 2], [4, 2, 2, 2]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact width2_2_2_4
  · exact width2_2_3_3
  · exact width2_2_4_2
  · exact width2_3_2_3
  · exact width2_3_3_2
  · exact width2_4_2_2
  · exact width3_2_2_3
  · exact width3_2_3_2
  · exact width3_3_2_2
  · exact width4_2_2_2

end Erdos151.Order67.ResidualTwelveTwentySeven.S56N3
