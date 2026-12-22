import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumericDegreeFour
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[76]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[3]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[12, 72, 48, 48], .iso 5 #[0, 3, 1, 5, 6, 4, 7, 9, 11, 8, 10, 2]⟩,
  ⟨[18, 48, 72, 72], .iso 5 #[0, 3, 1, 5, 6, 4, 9, 7, 8, 11, 2, 10]⟩,
  ⟨[48, 18, 72, 72], .iso 5 #[0, 1, 3, 5, 6, 4, 9, 7, 8, 11, 2, 10]⟩,
  ⟨[48, 48, 12, 72], .iso 5 #[0, 5, 6, 3, 1, 4, 7, 9, 11, 8, 10, 2]⟩,
  ⟨[48, 48, 72, 12], .iso 5 #[0, 5, 6, 1, 3, 4, 7, 9, 11, 8, 10, 2]⟩,
  ⟨[48, 48, 72, 72], .iso 7 #[0, 1, 2, 3, 4, 5, 7, 6, 10, 11, 8, 9]⟩,
  ⟨[72, 12, 48, 48], .iso 5 #[0, 1, 3, 5, 6, 4, 7, 9, 11, 8, 10, 2]⟩,
  ⟨[72, 72, 18, 48], .iso 5 #[0, 5, 6, 3, 1, 4, 9, 7, 8, 11, 2, 10]⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[72, 72, 48, 18], .iso 5 #[0, 5, 6, 1, 3, 4, 9, 7, 8, 11, 2, 10]⟩,
  ⟨[72, 72, 48, 48], .iso 7 #[0, 3, 4, 1, 2, 5, 7, 6, 10, 11, 8, 9]⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0 ++ part1

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows76_3_0 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width76_3_0 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [2, 2, 2, 2]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_76
    exactTwelveAtlasCoverage76_3_0 rowsEq rowsChecked

end Erdos151.Order67
