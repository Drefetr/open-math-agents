import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumericDegreeThree
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel8Rows[215]?.getD #[]
private abbrev neighbors := atlasLevel3Rows[2]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[1, 240, 0], .iso 6 #[0, 2, 11, 1, 10, 5, 4, 3, 6, 7, 8, 9]⟩,
  ⟨[2, 204, 0], .iso 6 #[0, 2, 11, 1, 5, 10, 6, 7, 4, 3, 9, 8]⟩,
  ⟨[4, 170, 0], .iso 6 #[0, 2, 11, 1, 4, 6, 10, 8, 5, 9, 3, 7]⟩,
  ⟨[8, 86, 0], .iso 6 #[0, 2, 11, 1, 4, 6, 8, 10, 9, 5, 7, 3]⟩,
  ⟨[16, 105, 0], .iso 6 #[0, 2, 11, 1, 6, 4, 5, 9, 10, 8, 7, 3]⟩,
  ⟨[32, 149, 0], .iso 6 #[0, 2, 11, 1, 6, 4, 9, 5, 8, 10, 3, 7]⟩,
  ⟨[64, 27, 0], .iso 6 #[0, 2, 11, 1, 8, 9, 4, 7, 6, 3, 10, 5]⟩,
  ⟨[128, 39, 0], .iso 6 #[0, 2, 11, 1, 8, 9, 7, 4, 3, 6, 5, 10]⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 8 3) := part0

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows215_2_0 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  exact part0Checked

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width215_2_0 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 3 outside neighbors budget masks)
    (hWidths : (List.range 3).map (fun i => residualRootMaskCard 8 (masks i)) = [1, 4, 0]) :
    let H := residualRootGraph 8 3 outside neighbors masks
    (∀ x, 3 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_215
    exactTwelveAtlasCoverage215_2_0 rowsEq rowsChecked

end Erdos151.Order67
