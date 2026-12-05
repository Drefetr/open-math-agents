import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumeric56B
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[4]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[6, 24, 5, 96], .iso 0 #[2, 3, 0, 11, 9, 8, 1, 10, 4, 5, 6, 7]⟩,
  ⟨[6, 96, 3, 24], .iso 0 #[2, 3, 0, 11, 9, 8, 10, 1, 6, 7, 4, 5]⟩,
  ⟨[24, 6, 96, 5], .iso 0 #[2, 0, 3, 9, 11, 8, 1, 10, 4, 5, 6, 7]⟩,
  ⟨[96, 6, 24, 3], .iso 0 #[2, 0, 3, 9, 11, 8, 10, 1, 6, 7, 4, 5]⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_4_0 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  exact part0Checked

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_4_0 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [2, 2, 2, 2]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_4_0 rowsEq rowsChecked

end Erdos151.Order67
