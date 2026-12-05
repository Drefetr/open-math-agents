import Order67TenResidueRootedNumeric56A
import Order67TenResidueRootedNumeric56B
import Order67TenResidueRootedNumeric56D
import Order67TenResidueRootedNumeric56E
import Order67TenResidueRootedNumeric56F
import Order67TenResidueRootedNumericDegreeFour
import Order67ResidualTwelveExactAtlasProfiles
import Order67ResidualRootPairTables

/-! The exact-width profiles whose rooted cut catalogues are empty. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

theorem residual_twelve_exact_atlas_width56_2_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) [3, 2, 2, 2] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_2_0 rfl rfl

theorem residual_twelve_exact_atlas_width56_2_3 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) [4, 2, 2, 1] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_2_3 rfl rfl

theorem residual_twelve_exact_atlas_width56_6_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 2, 2] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_6_0 rfl rfl

theorem residual_twelve_exact_atlas_width56_6_1 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 3, 1] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_6_1 rfl rfl

theorem residual_twelve_exact_atlas_width56_6_2 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 4, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_6_2 rfl rfl

theorem residual_twelve_exact_atlas_width56_6_3 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 3, 2, 1] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_6_3 rfl rfl

theorem residual_twelve_exact_atlas_width56_6_5 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 4, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_6_5 rfl rfl

theorem residual_twelve_exact_atlas_width56_6_6 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [3, 2, 2, 1] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_6_6 rfl rfl

theorem residual_twelve_exact_atlas_width56_6_9 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[56]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [4, 2, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_6_9 rfl rfl

theorem residual_twelve_exact_atlas_width57_6_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[57]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_57
    exactTwelveAtlasCoverage57_6_0 rfl rfl

theorem residual_twelve_exact_atlas_width63_2_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) [3, 2, 2, 1] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_63
    exactTwelveAtlasCoverage63_2_0 rfl rfl

theorem residual_twelve_exact_atlas_width63_3_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[3]?.getD #[]) [2, 2, 2, 2] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_63
    exactTwelveAtlasCoverage63_3_0 rfl rfl

theorem residual_twelve_exact_atlas_width63_6_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 2, 1] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_63
    exactTwelveAtlasCoverage63_6_0 rfl rfl

theorem residual_twelve_exact_atlas_width63_6_1 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 3, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_63
    exactTwelveAtlasCoverage63_6_1 rfl rfl

theorem residual_twelve_exact_atlas_width63_6_2 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 3, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_63
    exactTwelveAtlasCoverage63_6_2 rfl rfl

theorem residual_twelve_exact_atlas_width63_6_3 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[63]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [3, 2, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_63
    exactTwelveAtlasCoverage63_6_3 rfl rfl

theorem residual_twelve_exact_atlas_width70_6_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[70]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_70
    exactTwelveAtlasCoverage70_6_0 rfl rfl

theorem residual_twelve_exact_atlas_width76_2_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[2]?.getD #[]) [3, 2, 2, 1] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_76
    exactTwelveAtlasCoverage76_2_0 rfl rfl

theorem residual_twelve_exact_atlas_width76_6_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 2, 1] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_76
    exactTwelveAtlasCoverage76_6_0 rfl rfl

theorem residual_twelve_exact_atlas_width76_6_1 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 3, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_76
    exactTwelveAtlasCoverage76_6_1 rfl rfl

theorem residual_twelve_exact_atlas_width76_6_2 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 3, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_76
    exactTwelveAtlasCoverage76_6_2 rfl rfl

theorem residual_twelve_exact_atlas_width76_6_3 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[76]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [3, 2, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_76
    exactTwelveAtlasCoverage76_6_3 rfl rfl

theorem residual_twelve_exact_atlas_width88_6_0 :
    ResidualTwelveExactProfileCovered 7 4
      (atlasLevel7Rows[88]?.getD #[]) (atlasLevel4Rows[6]?.getD #[]) [2, 2, 2, 0] := by
  intro budget masks model hWidths
  exact residual_twelve_atlas_width_sound _ [] _ model hWidths residual_root_pair_tables_88
    exactTwelveAtlasCoverage88_6_0 rfl rfl

end Erdos151.Order67
