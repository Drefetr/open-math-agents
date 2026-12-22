import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumeric56C
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[4]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[13, 21, 8, 16], .degree (some (.inr 1))⟩,
  ⟨[13, 22, 8, 16], .degree (some (.inr 5))⟩,
  ⟨[13, 26, 4, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 21, 8, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 22, 8, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 26, 4, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 100, 2, 16], .iso 5 #[7, 9, 8, 4, 2, 0, 10, 11, 3, 1, 5, 6]⟩,
  ⟨[21, 13, 16, 8], .degree (some (.inr 1))⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[21, 14, 16, 8], .degree (some (.inr 5))⟩,
  ⟨[21, 26, 4, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 13, 16, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 14, 16, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 26, 4, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 100, 2, 8], .iso 5 #[7, 9, 8, 4, 2, 0, 10, 11, 1, 3, 5, 6]⟩,
  ⟨[26, 13, 16, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 14, 16, 4], .degree (some (.inr 5))⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part2 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[26, 21, 8, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 22, 8, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 38, 64, 4], .iso 5 #[7, 8, 9, 2, 4, 0, 11, 10, 5, 6, 3, 1]⟩,
  ⟨[26, 70, 32, 4], .iso 5 #[7, 8, 9, 2, 4, 0, 11, 10, 5, 6, 1, 3]⟩,
  ⟨[26, 100, 2, 4], .iso 7 #[5, 8, 9, 6, 7, 0, 10, 11, 1, 2, 3, 4]⟩,
  ⟨[35, 67, 32, 64], .degree (some (.inr 2))⟩,
  ⟨[35, 70, 32, 64], .degree (some (.inr 3))⟩,
  ⟨[35, 100, 2, 64], .degree (some (.inr 3))⟩]

private theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part3 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[38, 26, 4, 64], .iso 5 #[7, 9, 8, 4, 2, 0, 11, 10, 5, 6, 3, 1]⟩,
  ⟨[38, 67, 32, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 70, 32, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 100, 2, 64], .degree (some (.inr 3))⟩,
  ⟨[67, 35, 64, 32], .degree (some (.inr 2))⟩,
  ⟨[67, 38, 64, 32], .degree (some (.inr 3))⟩,
  ⟨[67, 100, 2, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 26, 4, 32], .iso 5 #[7, 9, 8, 4, 2, 0, 11, 10, 5, 6, 1, 3]⟩]

private theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part4 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[70, 35, 64, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 38, 64, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 100, 2, 32], .degree (some (.inr 3))⟩,
  ⟨[100, 14, 16, 2], .iso 5 #[7, 8, 9, 2, 4, 0, 10, 11, 3, 1, 5, 6]⟩,
  ⟨[100, 22, 8, 2], .iso 5 #[7, 8, 9, 2, 4, 0, 10, 11, 1, 3, 5, 6]⟩,
  ⟨[100, 26, 4, 2], .iso 7 #[5, 8, 9, 6, 7, 0, 11, 10, 3, 4, 1, 2]⟩,
  ⟨[100, 35, 64, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 38, 64, 2], .degree (some (.inr 3))⟩]

private theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part5 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[100, 67, 32, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 70, 32, 2], .degree (some (.inr 3))⟩]

private theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_4_3 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, part2Checked, part3Checked, part4Checked, part5Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_4_3 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [3, 3, 1, 1]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_4_3 rowsEq rowsChecked

end Erdos151.Order67
