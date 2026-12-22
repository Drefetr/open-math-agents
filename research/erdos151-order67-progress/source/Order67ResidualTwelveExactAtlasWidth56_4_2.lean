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
  ⟨[13, 20, 10, 16], .degree (some (.inr 5))⟩,
  ⟨[13, 24, 5, 16], .degree (some (.inr 1))⟩,
  ⟨[13, 24, 6, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 20, 9, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 20, 10, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 24, 5, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 96, 3, 16], .iso 5 #[3, 9, 0, 11, 1, 8, 10, 4, 7, 2, 5, 6]⟩,
  ⟨[21, 12, 18, 8], .degree (some (.inr 5))⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[21, 24, 5, 8], .degree (some (.inr 1))⟩,
  ⟨[21, 24, 6, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 12, 17, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 12, 18, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 24, 5, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 96, 3, 8], .iso 5 #[3, 9, 0, 11, 1, 8, 10, 4, 2, 7, 5, 6]⟩,
  ⟨[26, 6, 96, 4], .iso 7 #[6, 10, 7, 8, 5, 0, 11, 9, 3, 4, 1, 2]⟩,
  ⟨[26, 12, 17, 4], .degree (some (.inr 5))⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part2 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[26, 12, 18, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 20, 9, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 20, 10, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 36, 66, 4], .iso 5 #[4, 10, 2, 9, 7, 0, 11, 8, 5, 6, 1, 3]⟩,
  ⟨[26, 68, 34, 4], .iso 5 #[4, 10, 2, 9, 7, 0, 11, 8, 5, 6, 3, 1]⟩,
  ⟨[35, 66, 36, 64], .degree (some (.inr 3))⟩,
  ⟨[35, 96, 3, 64], .degree (some (.inr 2))⟩,
  ⟨[35, 96, 6, 64], .degree (some (.inr 3))⟩]

private theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part3 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[38, 24, 5, 64], .iso 5 #[3, 9, 0, 11, 1, 8, 4, 10, 5, 6, 7, 2]⟩,
  ⟨[38, 66, 33, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 66, 36, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 96, 3, 64], .degree (some (.inr 3))⟩,
  ⟨[67, 34, 68, 32], .degree (some (.inr 3))⟩,
  ⟨[67, 96, 3, 32], .degree (some (.inr 2))⟩,
  ⟨[67, 96, 6, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 24, 5, 32], .iso 5 #[3, 9, 0, 11, 1, 8, 4, 10, 5, 6, 2, 7]⟩]

private theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part4 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[70, 34, 65, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 34, 68, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 96, 3, 32], .degree (some (.inr 3))⟩,
  ⟨[100, 6, 24, 2], .iso 7 #[6, 10, 7, 8, 5, 0, 9, 11, 1, 2, 3, 4]⟩,
  ⟨[100, 10, 20, 2], .iso 5 #[4, 10, 2, 9, 7, 0, 8, 11, 1, 3, 5, 6]⟩,
  ⟨[100, 18, 12, 2], .iso 5 #[4, 10, 2, 9, 7, 0, 8, 11, 3, 1, 5, 6]⟩,
  ⟨[100, 34, 65, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 34, 68, 2], .degree (some (.inr 3))⟩]

private theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part5 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[100, 66, 33, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 66, 36, 2], .degree (some (.inr 3))⟩]

private theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_4_2 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, part2Checked, part3Checked, part4Checked, part5Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_4_2 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [3, 2, 2, 1]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_4_2 rowsEq rowsChecked

end Erdos151.Order67
