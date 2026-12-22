import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumeric56B
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[2]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[13, 21, 24, 16], .degree (some (.inr 1))⟩,
  ⟨[13, 22, 24, 16], .degree (some (.inr 5))⟩,
  ⟨[13, 26, 20, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 19, 96, 16], .iso 5 #[1, 2, 11, 0, 3, 10, 8, 7, 4, 9, 5, 6]⟩,
  ⟨[14, 21, 24, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 22, 24, 16], .degree (some (.inr 5))⟩,
  ⟨[14, 22, 96, 16], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[14, 26, 20, 16], .degree (some (.inr 5))⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[14, 100, 18, 16], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[14, 104, 17, 16], .iso 5 #[2, 1, 8, 4, 7, 10, 0, 3, 11, 9, 5, 6]⟩,
  ⟨[21, 13, 24, 8], .degree (some (.inr 1))⟩,
  ⟨[21, 14, 24, 8], .degree (some (.inr 5))⟩,
  ⟨[21, 26, 12, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 11, 96, 8], .iso 5 #[1, 2, 11, 0, 3, 10, 8, 7, 9, 4, 5, 6]⟩,
  ⟨[22, 13, 24, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 14, 24, 8], .degree (some (.inr 5))⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part2 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[22, 14, 96, 8], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 26, 12, 8], .degree (some (.inr 5))⟩,
  ⟨[22, 100, 10, 8], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 112, 9, 8], .iso 5 #[2, 1, 8, 4, 7, 10, 0, 3, 9, 11, 5, 6]⟩,
  ⟨[26, 13, 20, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 14, 20, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 21, 12, 4], .degree (some (.inr 5))⟩,
  ⟨[26, 22, 12, 4], .degree (some (.inr 5))⟩]

private theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part3 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[26, 38, 68, 4], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 70, 36, 4], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 100, 6, 4], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[35, 67, 96, 64], .degree (some (.inr 2))⟩,
  ⟨[35, 70, 96, 64], .degree (some (.inr 3))⟩,
  ⟨[35, 100, 66, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 26, 68, 64], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 56, 65, 64], .iso 5 #[2, 1, 8, 4, 7, 10, 3, 0, 5, 6, 11, 9]⟩]

private theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part4 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[38, 67, 96, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 69, 24, 64], .iso 5 #[1, 2, 11, 0, 3, 10, 7, 8, 5, 6, 4, 9]⟩,
  ⟨[38, 70, 24, 64], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 70, 96, 64], .degree (some (.inr 3))⟩,
  ⟨[38, 100, 66, 64], .degree (some (.inr 3))⟩,
  ⟨[67, 35, 96, 32], .degree (some (.inr 2))⟩,
  ⟨[67, 38, 96, 32], .degree (some (.inr 3))⟩,
  ⟨[67, 100, 34, 32], .degree (some (.inr 3))⟩]

private theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part5 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[70, 26, 36, 32], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 35, 96, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 37, 24, 32], .iso 5 #[1, 2, 11, 0, 3, 10, 7, 8, 5, 6, 9, 4]⟩,
  ⟨[70, 38, 24, 32], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 38, 96, 32], .degree (some (.inr 3))⟩,
  ⟨[70, 88, 33, 32], .iso 5 #[2, 1, 8, 4, 7, 10, 3, 0, 5, 6, 9, 11]⟩,
  ⟨[70, 100, 34, 32], .degree (some (.inr 3))⟩,
  ⟨[100, 14, 18, 2], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

private theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part6 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[100, 22, 10, 2], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 26, 6, 2], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 35, 66, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 38, 66, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 67, 34, 2], .degree (some (.inr 3))⟩,
  ⟨[100, 70, 34, 2], .degree (some (.inr 3))⟩]

private theorem part6Checked :
    part6.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_2_2 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, part2Checked, part3Checked, part4Checked, part5Checked, part6Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_2_2 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [3, 3, 2, 1]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_2_2 rowsEq rowsChecked

end Erdos151.Order67
