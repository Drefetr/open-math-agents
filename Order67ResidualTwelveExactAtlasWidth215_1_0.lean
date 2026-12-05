import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumericDegreeThree
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel8Rows[215]?.getD #[]
private abbrev neighbors := atlasLevel3Rows[1]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[27, 64, 64], .iso 6 #[2, 10, 0, 1, 8, 9, 4, 7, 6, 3, 11, 5]⟩,
  ⟨[39, 128, 128], .iso 6 #[2, 10, 0, 1, 8, 9, 7, 4, 3, 6, 5, 11]⟩,
  ⟨[86, 8, 8], .iso 6 #[2, 10, 0, 1, 4, 6, 8, 11, 9, 5, 7, 3]⟩,
  ⟨[105, 16, 16], .iso 6 #[2, 10, 0, 1, 6, 4, 5, 9, 11, 8, 7, 3]⟩,
  ⟨[149, 32, 32], .iso 6 #[2, 10, 0, 1, 6, 4, 9, 5, 8, 11, 3, 7]⟩,
  ⟨[170, 4, 4], .iso 6 #[2, 10, 0, 1, 4, 6, 11, 8, 5, 9, 3, 7]⟩,
  ⟨[204, 2, 2], .iso 6 #[2, 10, 0, 1, 5, 11, 6, 7, 4, 3, 9, 8]⟩,
  ⟨[240, 1, 1], .iso 6 #[2, 10, 0, 1, 11, 5, 4, 3, 6, 7, 8, 9]⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 8 3) := part0

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows215_1_0 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  exact part0Checked

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width215_1_0 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 3 outside neighbors budget masks)
    (hWidths : (List.range 3).map (fun i => residualRootMaskCard 8 (masks i)) = [4, 1, 1]) :
    let H := residualRootGraph 8 3 outside neighbors masks
    (∀ x, 3 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_215
    exactTwelveAtlasCoverage215_1_0 rowsEq rowsChecked

end Erdos151.Order67
