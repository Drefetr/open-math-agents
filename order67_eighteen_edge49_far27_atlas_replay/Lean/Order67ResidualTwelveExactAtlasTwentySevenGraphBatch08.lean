import Order67ResidualTwelveExactAtlasTwentySevenIsoFacts08
import Order67ResidualTwelveExactAtlasTwentySevenIsoSound
import Order67ResidualTwelveExactAtlasTwentySevenKernelBatch08
import Order67ResidualTwelveExactAtlasTwentySevenKernelBridge
import Order67ResidualRootPairTables
import Order67FourFiveEighteenEdge49Far27Replay

/-! Lift the checked cuts through their concrete rooted isomorphisms. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S57N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS57N2.outside
abbrev near := KernelS57N2.near

private theorem outside_eq : atlasLevel7Rows[57]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS57N2.common KernelS57N2.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_57

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS57N2.options := width_options_check_sound IsoS57N2.widths

private theorem farChecked : KernelS57N2.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS57N2.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS57N2.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS57N2.checked

private theorem witnessMasks_eq : KernelS57N2.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS57N2.masks

private theorem width3_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS57N2.select3_2_2_1) (accept := KernelS57N2.accept3_2_2_1)
  · intro masks
    unfold KernelS57N2.accept3_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS57N2.checked3_2_2_1

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[3, 2, 2, 1]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width3_2_2_1

end Erdos151.Order67.ResidualTwelveTwentySeven.S57N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S57N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS57N3.outside
abbrev near := KernelS57N3.near

private theorem outside_eq : atlasLevel7Rows[57]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS57N3.common KernelS57N3.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_57

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS57N3.options := width_options_check_sound IsoS57N3.widths

private theorem farChecked : KernelS57N3.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS57N3.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS57N3.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS57N3.checked

private theorem witnessMasks_eq : KernelS57N3.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS57N3.masks

private theorem width2_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS57N3.select2_2_2_2) (accept := KernelS57N3.accept2_2_2_2)
  · intro masks
    unfold KernelS57N3.accept2_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS57N3.checked2_2_2_2

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 2]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width2_2_2_2

end Erdos151.Order67.ResidualTwelveTwentySeven.S57N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S57N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS57N6.outside
abbrev near := KernelS57N6.near

private theorem outside_eq : atlasLevel7Rows[57]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS57N6.common KernelS57N6.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_57

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS57N6.options := width_options_check_sound IsoS57N6.widths

private theorem farChecked : KernelS57N6.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS57N6.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS57N6.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS57N6.checked

private theorem witnessMasks_eq : KernelS57N6.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS57N6.masks

private theorem width2_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS57N6.select2_2_2_1) (accept := KernelS57N6.accept2_2_2_1)
  · intro masks
    unfold KernelS57N6.accept2_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS57N6.checked2_2_2_1

private theorem width2_2_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS57N6.select2_2_3_0) (accept := KernelS57N6.accept2_2_3_0)
  · intro masks
    unfold KernelS57N6.accept2_2_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS57N6.checked2_2_3_0

private theorem width2_3_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS57N6.select2_3_2_0) (accept := KernelS57N6.accept2_3_2_0)
  · intro masks
    unfold KernelS57N6.accept2_3_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS57N6.checked2_3_2_0

private theorem width3_2_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS57N6.select3_2_2_0) (accept := KernelS57N6.accept3_2_2_0)
  · intro masks
    unfold KernelS57N6.accept3_2_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS57N6.checked3_2_2_0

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

end Erdos151.Order67.ResidualTwelveTwentySeven.S57N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S63N1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS63N1.outside
abbrev near := KernelS63N1.near

private theorem outside_eq : atlasLevel7Rows[63]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS63N1.common KernelS63N1.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_63

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS63N1.options := width_options_check_sound IsoS63N1.widths

private theorem farChecked : KernelS63N1.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS63N1.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS63N1.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS63N1.checked

private theorem witnessMasks_eq : KernelS63N1.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS63N1.masks

private theorem width3_3_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N1.select3_3_2_2) (accept := KernelS63N1.accept3_3_2_2)
  · intro masks
    unfold KernelS63N1.accept3_3_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N1.checked3_3_2_2

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[3, 3, 2, 2]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width3_3_2_2

end Erdos151.Order67.ResidualTwelveTwentySeven.S63N1

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S63N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS63N2.outside
abbrev near := KernelS63N2.near

private theorem outside_eq : atlasLevel7Rows[63]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS63N2.common KernelS63N2.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_63

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS63N2.options := width_options_check_sound IsoS63N2.widths

private theorem farChecked : KernelS63N2.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS63N2.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS63N2.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS63N2.checked

private theorem witnessMasks_eq : KernelS63N2.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS63N2.masks

private theorem width3_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N2.select3_2_2_2) (accept := KernelS63N2.accept3_2_2_2)
  · intro masks
    unfold KernelS63N2.accept3_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N2.checked3_2_2_2

private theorem width3_2_3_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 3, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N2.select3_2_3_1) (accept := KernelS63N2.accept3_2_3_1)
  · intro masks
    unfold KernelS63N2.accept3_2_3_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N2.checked3_2_3_1

private theorem width3_3_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N2.select3_3_2_1) (accept := KernelS63N2.accept3_3_2_1)
  · intro masks
    unfold KernelS63N2.accept3_3_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N2.checked3_3_2_1

private theorem width4_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [4, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N2.select4_2_2_1) (accept := KernelS63N2.accept4_2_2_1)
  · intro masks
    unfold KernelS63N2.accept4_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N2.checked4_2_2_1

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[3, 2, 2, 2], [3, 2, 3, 1], [3, 3, 2, 1], [4, 2, 2, 1]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact width3_2_2_2
  · exact width3_2_3_1
  · exact width3_3_2_1
  · exact width4_2_2_1

end Erdos151.Order67.ResidualTwelveTwentySeven.S63N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S63N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS63N3.outside
abbrev near := KernelS63N3.near

private theorem outside_eq : atlasLevel7Rows[63]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS63N3.common KernelS63N3.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_63

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS63N3.options := width_options_check_sound IsoS63N3.widths

private theorem farChecked : KernelS63N3.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS63N3.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS63N3.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS63N3.checked

private theorem witnessMasks_eq : KernelS63N3.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS63N3.masks

private theorem width2_2_2_3 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 3] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N3.select2_2_2_3) (accept := KernelS63N3.accept2_2_2_3)
  · intro masks
    unfold KernelS63N3.accept2_2_2_3 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N3.checked2_2_2_3

private theorem width2_2_3_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 3, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N3.select2_2_3_2) (accept := KernelS63N3.accept2_2_3_2)
  · intro masks
    unfold KernelS63N3.accept2_2_3_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N3.checked2_2_3_2

private theorem width2_3_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N3.select2_3_2_2) (accept := KernelS63N3.accept2_3_2_2)
  · intro masks
    unfold KernelS63N3.accept2_3_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N3.checked2_3_2_2

private theorem width3_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N3.select3_2_2_2) (accept := KernelS63N3.accept3_2_2_2)
  · intro masks
    unfold KernelS63N3.accept3_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N3.checked3_2_2_2

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 3], [2, 2, 3, 2], [2, 3, 2, 2], [3, 2, 2, 2]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact width2_2_2_3
  · exact width2_2_3_2
  · exact width2_3_2_2
  · exact width3_2_2_2

end Erdos151.Order67.ResidualTwelveTwentySeven.S63N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S63N4

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS63N4.outside
abbrev near := KernelS63N4.near

private theorem outside_eq : atlasLevel7Rows[63]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS63N4.common KernelS63N4.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_63

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS63N4.options := width_options_check_sound IsoS63N4.widths

private theorem farChecked : KernelS63N4.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS63N4.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS63N4.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS63N4.checked

private theorem witnessMasks_eq : KernelS63N4.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS63N4.masks

private theorem width2_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N4.select2_2_2_2) (accept := KernelS63N4.accept2_2_2_2)
  · intro masks
    unfold KernelS63N4.accept2_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N4.checked2_2_2_2

private theorem width2_3_1_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 1, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N4.select2_3_1_2) (accept := KernelS63N4.accept2_3_1_2)
  · intro masks
    unfold KernelS63N4.accept2_3_1_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N4.checked2_3_1_2

private theorem width3_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N4.select3_2_2_1) (accept := KernelS63N4.accept3_2_2_1)
  · intro masks
    unfold KernelS63N4.accept3_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N4.checked3_2_2_1

private theorem width3_3_1_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 1, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N4.select3_3_1_1) (accept := KernelS63N4.accept3_3_1_1)
  · intro masks
    unfold KernelS63N4.accept3_3_1_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N4.checked3_3_1_1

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

end Erdos151.Order67.ResidualTwelveTwentySeven.S63N4

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S63N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS63N6.outside
abbrev near := KernelS63N6.near

private theorem outside_eq : atlasLevel7Rows[63]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS63N6.common KernelS63N6.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_63

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS63N6.options := width_options_check_sound IsoS63N6.widths

private theorem farChecked : KernelS63N6.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS63N6.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS63N6.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS63N6.checked

private theorem witnessMasks_eq : KernelS63N6.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS63N6.masks

private theorem width2_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select2_2_2_2) (accept := KernelS63N6.accept2_2_2_2)
  · intro masks
    unfold KernelS63N6.accept2_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked2_2_2_2

private theorem width2_2_3_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 3, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select2_2_3_1) (accept := KernelS63N6.accept2_2_3_1)
  · intro masks
    unfold KernelS63N6.accept2_2_3_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked2_2_3_1

private theorem width2_2_4_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 4, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select2_2_4_0) (accept := KernelS63N6.accept2_2_4_0)
  · intro masks
    unfold KernelS63N6.accept2_2_4_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked2_2_4_0

private theorem width2_3_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select2_3_2_1) (accept := KernelS63N6.accept2_3_2_1)
  · intro masks
    unfold KernelS63N6.accept2_3_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked2_3_2_1

private theorem width2_3_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select2_3_3_0) (accept := KernelS63N6.accept2_3_3_0)
  · intro masks
    unfold KernelS63N6.accept2_3_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked2_3_3_0

private theorem width2_4_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 4, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select2_4_2_0) (accept := KernelS63N6.accept2_4_2_0)
  · intro masks
    unfold KernelS63N6.accept2_4_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked2_4_2_0

private theorem width3_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select3_2_2_1) (accept := KernelS63N6.accept3_2_2_1)
  · intro masks
    unfold KernelS63N6.accept3_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked3_2_2_1

private theorem width3_2_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select3_2_3_0) (accept := KernelS63N6.accept3_2_3_0)
  · intro masks
    unfold KernelS63N6.accept3_2_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked3_2_3_0

private theorem width3_3_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 3, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select3_3_2_0) (accept := KernelS63N6.accept3_3_2_0)
  · intro masks
    unfold KernelS63N6.accept3_3_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked3_3_2_0

private theorem width4_2_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [4, 2, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS63N6.select4_2_2_0) (accept := KernelS63N6.accept4_2_2_0)
  · intro masks
    unfold KernelS63N6.accept4_2_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS63N6.checked4_2_2_0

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

end Erdos151.Order67.ResidualTwelveTwentySeven.S63N6

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S70N2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS70N2.outside
abbrev near := KernelS70N2.near

private theorem outside_eq : atlasLevel7Rows[70]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS70N2.common KernelS70N2.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_70

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS70N2.options := width_options_check_sound IsoS70N2.widths

private theorem farChecked : KernelS70N2.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS70N2.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS70N2.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS70N2.checked

private theorem witnessMasks_eq : KernelS70N2.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS70N2.masks

private theorem width3_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS70N2.select3_2_2_1) (accept := KernelS70N2.accept3_2_2_1)
  · intro masks
    unfold KernelS70N2.accept3_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS70N2.checked3_2_2_1

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[3, 2, 2, 1]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width3_2_2_1

end Erdos151.Order67.ResidualTwelveTwentySeven.S70N2

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S70N3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS70N3.outside
abbrev near := KernelS70N3.near

private theorem outside_eq : atlasLevel7Rows[70]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS70N3.common KernelS70N3.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_70

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS70N3.options := width_options_check_sound IsoS70N3.widths

private theorem farChecked : KernelS70N3.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS70N3.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS70N3.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS70N3.checked

private theorem witnessMasks_eq : KernelS70N3.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS70N3.masks

private theorem width2_2_2_2 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 2] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS70N3.select2_2_2_2) (accept := KernelS70N3.accept2_2_2_2)
  · intro masks
    unfold KernelS70N3.accept2_2_2_2 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS70N3.checked2_2_2_2

theorem pairCovered :
    ResidualTwelveTwentySevenPairCovered 7 4 outside near eighteenEdge49Far27Labels := by
  apply residual_twelve_twenty_seven_pair_of_profiles (profiles := [[2, 2, 2, 2]]) (by decide +kernel)
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  subst w
  exact width2_2_2_2

end Erdos151.Order67.ResidualTwelveTwentySeven.S70N3

namespace Erdos151.Order67.ResidualTwelveTwentySeven.S70N6

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev outside := KernelS70N6.outside
abbrev near := KernelS70N6.near

private theorem outside_eq : atlasLevel7Rows[70]?.getD #[] = outside := by decide +kernel

private theorem pairTables : ResidualRootPackedTablesValid 7 outside KernelS70N6.common KernelS70N6.touching := by
  rw [← outside_eq]
  exact residual_root_pair_tables_70

private theorem optionsChecked :
    ResidualRootWidthOptionsValid 7 outside KernelS70N6.options := width_options_check_sound IsoS70N6.widths

private theorem farChecked : KernelS70N6.farPerms.all (residualRootRelabelCheck 7 outside) = true := by decide +kernel
private theorem nearChecked : KernelS70N6.nearPerms.all (residualRootRelabelCheck 4 near) = true := by decide +kernel

private def witnesses : Array (ResidualTwelveAtlasRow 7 4) :=
  IsoS70N6.rows.map (IsoWitness.toAtlasRow 7 4)

private theorem witnessesChecked :
    witnesses.all (residualTwelveAtlasRowCheck 7 4 outside near eighteenEdge49Far27Labels) = true := by
  rw [← iso_target_rows_eq]
  exact iso_checks_atlas_rows_sound IsoS70N6.checked

private theorem witnessMasks_eq : KernelS70N6.witnessMasks = witnesses.map (·.masks) := by
  simpa only [witnesses, Array.map_map, Function.comp_def, IsoWitness.toAtlasRow] using IsoS70N6.masks

private theorem width2_2_2_1 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 2, 1] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS70N6.select2_2_2_1) (accept := KernelS70N6.accept2_2_2_1)
  · intro masks
    unfold KernelS70N6.accept2_2_2_1 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS70N6.checked2_2_2_1

private theorem width2_2_3_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 2, 3, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS70N6.select2_2_3_0) (accept := KernelS70N6.accept2_2_3_0)
  · intro masks
    unfold KernelS70N6.accept2_2_3_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS70N6.checked2_2_3_0

private theorem width2_3_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [2, 3, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS70N6.select2_3_2_0) (accept := KernelS70N6.accept2_3_2_0)
  · intro masks
    unfold KernelS70N6.accept2_3_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS70N6.checked2_3_2_0

private theorem width3_2_2_0 :
    ResidualTwelveTwentySevenProfileCovered 7 4 outside near [3, 2, 2, 0] eighteenEdge49Far27Labels := by
  apply routed_profile_of_kernel_search (d := 4) (by decide) pairTables optionsChecked farChecked nearChecked
    witnessesChecked (select := KernelS70N6.select3_2_2_0) (accept := KernelS70N6.accept3_2_2_0)
  · intro masks
    unfold KernelS70N6.accept3_2_2_0 residualTwelveTwentySevenLeaf
    rw [witnessMasks_eq]
  · exact KernelS70N6.checked3_2_2_0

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

end Erdos151.Order67.ResidualTwelveTwentySeven.S70N6
