import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumeric56A
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[3]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[12, 100, 18, 18], .iso 0 #[0, 2, 9, 4, 5, 1, 8, 11, 3, 10, 6, 7]⟩,
  ⟨[20, 100, 10, 10], .iso 0 #[0, 2, 9, 4, 5, 1, 8, 11, 10, 3, 6, 7]⟩,
  ⟨[34, 26, 68, 68], .iso 0 #[0, 2, 9, 4, 5, 1, 11, 8, 6, 7, 3, 10]⟩,
  ⟨[66, 26, 36, 36], .iso 0 #[0, 2, 9, 4, 5, 1, 11, 8, 6, 7, 10, 3]⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_3_2 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  exact part0Checked

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_3_2 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [2, 3, 2, 2]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_3_2 rowsEq rowsChecked

end Erdos151.Order67
