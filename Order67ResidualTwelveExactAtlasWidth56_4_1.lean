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
  ⟨[6, 26, 4, 96], .iso 7 #[6, 7, 10, 5, 8, 0, 11, 9, 3, 4, 1, 2]⟩,
  ⟨[6, 100, 2, 24], .iso 7 #[6, 7, 10, 5, 8, 0, 9, 11, 1, 2, 3, 4]⟩,
  ⟨[10, 100, 2, 20], .iso 5 #[4, 2, 10, 7, 9, 0, 8, 11, 1, 3, 5, 6]⟩,
  ⟨[12, 21, 8, 18], .degree (some (.inr 5))⟩,
  ⟨[12, 22, 8, 17], .degree (some (.inr 5))⟩,
  ⟨[12, 22, 8, 18], .degree (some (.inr 5))⟩,
  ⟨[12, 26, 4, 17], .degree (some (.inr 5))⟩,
  ⟨[12, 26, 4, 18], .degree (some (.inr 5))⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[18, 100, 2, 12], .iso 5 #[4, 2, 10, 7, 9, 0, 8, 11, 3, 1, 5, 6]⟩,
  ⟨[20, 13, 16, 10], .degree (some (.inr 5))⟩,
  ⟨[20, 14, 16, 9], .degree (some (.inr 5))⟩,
  ⟨[20, 14, 16, 10], .degree (some (.inr 5))⟩,
  ⟨[20, 26, 4, 9], .degree (some (.inr 5))⟩,
  ⟨[20, 26, 4, 10], .degree (some (.inr 5))⟩,
  ⟨[24, 13, 16, 5], .degree (some (.inr 1))⟩,
  ⟨[24, 13, 16, 6], .degree (some (.inr 5))⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part2 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[24, 14, 16, 5], .degree (some (.inr 5))⟩,
  ⟨[24, 21, 8, 5], .degree (some (.inr 1))⟩,
  ⟨[24, 21, 8, 6], .degree (some (.inr 5))⟩,
  ⟨[24, 22, 8, 5], .degree (some (.inr 5))⟩,
  ⟨[24, 38, 64, 5], .iso 5 #[3, 0, 9, 1, 11, 8, 4, 10, 5, 6, 7, 2]⟩,
  ⟨[24, 70, 32, 5], .iso 5 #[3, 0, 9, 1, 11, 8, 4, 10, 5, 6, 2, 7]⟩,
  ⟨[34, 67, 32, 68], .degree (some (.inr 3))⟩,
  ⟨[34, 70, 32, 65], .degree (some (.inr 3))⟩]

private theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part3 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[34, 70, 32, 68], .degree (some (.inr 3))⟩,
  ⟨[34, 100, 2, 65], .degree (some (.inr 3))⟩,
  ⟨[34, 100, 2, 68], .degree (some (.inr 3))⟩,
  ⟨[36, 26, 4, 66], .iso 5 #[4, 2, 10, 7, 9, 0, 11, 8, 5, 6, 1, 3]⟩,
  ⟨[66, 35, 64, 36], .degree (some (.inr 3))⟩,
  ⟨[66, 38, 64, 33], .degree (some (.inr 3))⟩,
  ⟨[66, 38, 64, 36], .degree (some (.inr 3))⟩,
  ⟨[66, 100, 2, 33], .degree (some (.inr 3))⟩]

private theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part4 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[66, 100, 2, 36], .degree (some (.inr 3))⟩,
  ⟨[68, 26, 4, 34], .iso 5 #[4, 2, 10, 7, 9, 0, 11, 8, 5, 6, 3, 1]⟩,
  ⟨[96, 14, 16, 3], .iso 5 #[3, 0, 9, 1, 11, 8, 10, 4, 7, 2, 5, 6]⟩,
  ⟨[96, 22, 8, 3], .iso 5 #[3, 0, 9, 1, 11, 8, 10, 4, 2, 7, 5, 6]⟩,
  ⟨[96, 35, 64, 3], .degree (some (.inr 2))⟩,
  ⟨[96, 35, 64, 6], .degree (some (.inr 3))⟩,
  ⟨[96, 38, 64, 3], .degree (some (.inr 3))⟩,
  ⟨[96, 67, 32, 3], .degree (some (.inr 2))⟩]

private theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part5 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[96, 67, 32, 6], .degree (some (.inr 3))⟩,
  ⟨[96, 70, 32, 3], .degree (some (.inr 3))⟩]

private theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_4_1 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, part2Checked, part3Checked, part4Checked, part5Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_4_1 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [2, 3, 1, 2]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_4_1 rowsEq rowsChecked

end Erdos151.Order67
