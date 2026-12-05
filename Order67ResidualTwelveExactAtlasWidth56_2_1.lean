import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumeric56A
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[2]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[13, 20, 26, 16], .degree (some (.inr 5))⟩,
  ⟨[13, 24, 21, 16], .degree (some (.inr 1))⟩,
  ⟨[13, 24, 22, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 17, 104, 16], .iso 5 #[2, 1, 4, 8, 7, 10, 0, 3, 11, 9, 5, 6]⟩,
  ⟨[14, 18, 100, 16], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[14, 20, 26, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 24, 21, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 24, 22, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 96, 19, 16], .iso 5 #[1, 2, 0, 11, 3, 10, 8, 7, 4, 9, 5, 6]⟩,
  ⟨[14, 96, 22, 16], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[21, 12, 26, 8], .degree (some (.inr 5))⟩,
  ⟨[21, 24, 13, 8], .degree (some (.inr 1))⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[21, 24, 14, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 9, 112, 8], .iso 5 #[2, 1, 4, 8, 7, 10, 0, 3, 9, 11, 5, 6]⟩,
  ⟨[22, 10, 100, 8], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 12, 26, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 24, 13, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 24, 14, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 96, 11, 8], .iso 5 #[1, 2, 0, 11, 3, 10, 8, 7, 9, 4, 5, 6]⟩,
  ⟨[22, 96, 14, 8], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 6, 100, 4], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 12, 21, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 12, 22, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 20, 13, 4], .degree (some (.inr 5))⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part2 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[26, 20, 14, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 36, 70, 4], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 68, 38, 4], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[35, 66, 100, 64], .degree (some (.inr 3))⟩,
  ⟨[35, 96, 67, 64], .degree (some (.inr 2))⟩,
  ⟨[35, 96, 70, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 24, 69, 64], .iso 5 #[1, 2, 0, 11, 3, 10, 7, 8, 5, 6, 4, 9]⟩,
  ⟨[38, 24, 70, 64], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 65, 56, 64], .iso 5 #[2, 1, 4, 8, 7, 10, 3, 0, 5, 6, 11, 9]⟩,
  ⟨[38, 66, 100, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 68, 26, 64], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 96, 67, 64], .degree (some (.inr 3))⟩]

private theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part3 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[38, 96, 70, 64], .degree (some (.inr 3))⟩,
  ⟨[67, 34, 100, 32], .degree (some (.inr 3))⟩,
  ⟨[67, 96, 35, 32], .degree (some (.inr 2))⟩,
  ⟨[67, 96, 38, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 24, 37, 32], .iso 5 #[1, 2, 0, 11, 3, 10, 7, 8, 5, 6, 9, 4]⟩,
  ⟨[70, 24, 38, 32], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 33, 88, 32], .iso 5 #[2, 1, 4, 8, 7, 10, 3, 0, 5, 6, 9, 11]⟩,
  ⟨[70, 34, 100, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 36, 26, 32], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 96, 35, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 96, 38, 32], .degree (some (.inr 3))⟩,
  ⟨[100, 6, 26, 2], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

private theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part4 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[100, 10, 22, 2], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 18, 14, 2], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 34, 67, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 34, 70, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 66, 35, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 66, 38, 2], .degree (some (.inr 3))⟩]

private theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0 ++ part1 ++ part2 ++ part3 ++ part4

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_2_1 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, part2Checked, part3Checked, part4Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_2_1 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [3, 2, 3, 1]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_2_1 rowsEq rowsChecked

end Erdos151.Order67
