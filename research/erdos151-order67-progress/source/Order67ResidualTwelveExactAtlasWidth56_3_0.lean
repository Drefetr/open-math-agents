import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumeric56A
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated degree-four width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[3]?.getD #[]

private def rows : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[10, 10, 20, 100], .iso 0 #[0, 4, 5, 2, 9, 1, 8, 11, 10, 3, 6, 7]⟩,
  ⟨[18, 18, 12, 100], .iso 0 #[0, 4, 5, 2, 9, 1, 8, 11, 3, 10, 6, 7]⟩,
  ⟨[36, 36, 66, 26], .iso 0 #[0, 4, 5, 2, 9, 1, 11, 8, 6, 7, 10, 3]⟩,
  ⟨[68, 68, 34, 26], .iso 0 #[0, 4, 5, 2, 9, 1, 11, 8, 6, 7, 3, 10]⟩]

private theorem rows_eq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_3_0 := by
  decide +kernel

private theorem rows_checked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_3_0 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [2, 2, 2, 3]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_3_0 rows_eq rows_checked

end Erdos151.Order67
