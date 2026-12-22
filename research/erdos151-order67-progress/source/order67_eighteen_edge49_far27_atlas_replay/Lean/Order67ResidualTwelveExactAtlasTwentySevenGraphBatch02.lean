import Order67ResidualTwelveExactAtlasTwentySevenIsoFacts02
import Order67ResidualTwelveExactAtlasTwentySevenIsoSound
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch02
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift the checked cuts through their concrete rooted isomorphisms. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S46N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS46N6.outside
abbrev near := KernelS46N6.near

private theorem outside_eq : atlasLevel7Rows[46]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS46N6.common KernelS46N6.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_46

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS46N6.options := width_options_check_sound IsoS46N6.widths

private theorem farChecked : KernelS46N6.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS46N6.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS46N6.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS46N6.checked

private theorem witnessMasks_eq : KernelS46N6.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS46N6.masks

private theorem width2_2_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS46N6.select2_2_2_0) (accept := KernelS46N6.accept2_2_2_0)
  · intro masks
    unfold KernelS46N6.accept2_2_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS46N6.checked2_2_2_0

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 0]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width2_2_2_0

end Erdos151.Order67.ResidualTwelveTwentySeven.S46N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S55N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS55N6.outside
abbrev near := KernelS55N6.near

private theorem outside_eq : atlasLevel7Rows[55]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS55N6.common KernelS55N6.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_55

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS55N6.options := width_options_check_sound IsoS55N6.widths

private theorem farChecked : KernelS55N6.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS55N6.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS55N6.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS55N6.checked

private theorem witnessMasks_eq : KernelS55N6.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS55N6.masks

private theorem width2_2_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS55N6.select2_2_2_0) (accept := KernelS55N6.accept2_2_2_0)
  · intro masks
    unfold KernelS55N6.accept2_2_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS55N6.checked2_2_2_0

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 0]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width2_2_2_0

end Erdos151.Order67.ResidualTwelveTwentySeven.S55N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S56N1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS56N1.outside
abbrev near := KernelS56N1.near

private theorem outside_eq : atlasLevel7Rows[56]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS56N1.common KernelS56N1.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_56

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS56N1.options := width_options_check_sound IsoS56N1.widths

private theorem farChecked : KernelS56N1.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS56N1.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS56N1.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS56N1.checked

private theorem witnessMasks_eq : KernelS56N1.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS56N1.masks

private theorem width3_3_2_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 2, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N1.select3_3_2_3) (accept := KernelS56N1.accept3_3_2_3)
  · intro masks
    unfold KernelS56N1.accept3_3_2_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N1.checked3_3_2_3

private theorem width3_3_3_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 3, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N1.select3_3_3_2) (accept := KernelS56N1.accept3_3_3_2)
  · intro masks
    unfold KernelS56N1.accept3_3_3_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N1.checked3_3_3_2

private theorem width3_4_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 4, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N1.select3_4_2_2) (accept := KernelS56N1.accept3_4_2_2)
  · intro masks
    unfold KernelS56N1.accept3_4_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N1.checked3_4_2_2

private theorem width4_3_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [4, 3, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS56N1.select4_3_2_2) (accept := KernelS56N1.accept4_3_2_2)
  · intro masks
    unfold KernelS56N1.accept4_3_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS56N1.checked4_3_2_2

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[3, 3, 2, 3], [3, 3, 3, 2], [3, 4, 2, 2], [4, 3, 2, 2]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact width3_3_2_3
  · exact width3_3_3_2
  · exact width3_4_2_2
  · exact width4_3_2_2

end Erdos151.Order67.ResidualTwelveTwentySeven.S56N1
