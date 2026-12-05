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
  ⟨[5, 162, 0], .iso 1 #[0, 5, 11, 1, 10, 8, 9, 4, 2, 7, 3, 6]⟩,
  ⟨[5, 176, 0], .iso 1 #[0, 5, 11, 1, 9, 2, 10, 3, 8, 6, 4, 7]⟩,
  ⟨[6, 168, 0], .iso 4 #[0, 5, 11, 1, 3, 10, 9, 7, 4, 8, 2, 6]⟩,
  ⟨[6, 200, 0], .iso 4 #[0, 5, 11, 1, 4, 9, 10, 6, 3, 2, 8, 7]⟩,
  ⟨[9, 82, 0], .iso 1 #[0, 5, 11, 1, 10, 8, 4, 9, 7, 2, 6, 3]⟩,
  ⟨[9, 112, 0], .iso 1 #[0, 5, 11, 1, 9, 2, 3, 10, 6, 8, 7, 4]⟩,
  ⟨[10, 84, 0], .iso 4 #[0, 5, 11, 1, 3, 10, 7, 9, 8, 4, 6, 2]⟩,
  ⟨[10, 196, 0], .iso 4 #[0, 5, 11, 1, 4, 9, 6, 10, 2, 3, 7, 8]⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[12, 82, 0], .iso 3 #[0, 5, 11, 1, 4, 6, 10, 9, 8, 2, 7, 3]⟩,
  ⟨[12, 162, 0], .iso 3 #[0, 5, 11, 1, 4, 6, 9, 10, 2, 8, 3, 7]⟩,
  ⟨[12, 194, 0], .iso 2 #[0, 5, 11, 1, 2, 6, 10, 9, 3, 4, 7, 8]⟩,
  ⟨[17, 104, 0], .iso 4 #[0, 5, 11, 1, 10, 3, 4, 8, 9, 7, 6, 2]⟩,
  ⟨[17, 224, 0], .iso 4 #[0, 5, 11, 1, 9, 4, 3, 2, 10, 6, 7, 8]⟩,
  ⟨[18, 73, 0], .iso 1 #[0, 5, 11, 1, 8, 10, 2, 7, 9, 4, 6, 3]⟩,
  ⟨[18, 76, 0], .iso 1 #[0, 5, 11, 1, 2, 9, 8, 6, 10, 3, 7, 4]⟩,
  ⟨[24, 67, 0], .iso 2 #[0, 5, 11, 1, 8, 7, 3, 9, 10, 4, 6, 2]⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part2 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[24, 70, 0], .iso 3 #[0, 5, 11, 1, 3, 7, 8, 9, 10, 2, 6, 4]⟩,
  ⟨[24, 97, 0], .iso 3 #[0, 5, 11, 1, 7, 3, 2, 10, 9, 8, 6, 4]⟩,
  ⟨[33, 148, 0], .iso 4 #[0, 5, 11, 1, 10, 3, 8, 4, 7, 9, 2, 6]⟩,
  ⟨[33, 208, 0], .iso 4 #[0, 5, 11, 1, 9, 4, 2, 3, 6, 10, 8, 7]⟩,
  ⟨[34, 133, 0], .iso 1 #[0, 5, 11, 1, 8, 10, 7, 2, 4, 9, 3, 6]⟩,
  ⟨[34, 140, 0], .iso 1 #[0, 5, 11, 1, 2, 9, 6, 8, 3, 10, 4, 7]⟩,
  ⟨[36, 131, 0], .iso 2 #[0, 5, 11, 1, 8, 7, 9, 3, 4, 10, 2, 6]⟩,
  ⟨[36, 138, 0], .iso 3 #[0, 5, 11, 1, 3, 7, 9, 8, 2, 10, 4, 6]⟩]

private theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part3 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[36, 145, 0], .iso 3 #[0, 5, 11, 1, 7, 3, 10, 2, 8, 9, 4, 6]⟩,
  ⟨[48, 73, 0], .iso 3 #[0, 5, 11, 1, 6, 4, 2, 8, 9, 10, 7, 3]⟩,
  ⟨[48, 133, 0], .iso 3 #[0, 5, 11, 1, 6, 4, 8, 2, 10, 9, 3, 7]⟩,
  ⟨[48, 193, 0], .iso 2 #[0, 5, 11, 1, 6, 2, 3, 4, 10, 9, 8, 7]⟩,
  ⟨[65, 26, 0], .iso 3 #[0, 5, 11, 1, 10, 8, 4, 7, 6, 3, 9, 2]⟩,
  ⟨[65, 56, 0], .iso 2 #[0, 5, 11, 1, 10, 3, 2, 7, 6, 8, 9, 4]⟩,
  ⟨[65, 176, 0], .iso 3 #[0, 5, 11, 1, 9, 2, 4, 3, 6, 7, 10, 8]⟩,
  ⟨[66, 25, 0], .iso 3 #[0, 5, 11, 1, 8, 10, 3, 6, 7, 4, 9, 2]⟩]

private theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part4 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[66, 28, 0], .iso 2 #[0, 5, 11, 1, 3, 10, 8, 6, 7, 2, 9, 4]⟩,
  ⟨[66, 140, 0], .iso 3 #[0, 5, 11, 1, 2, 9, 7, 6, 3, 4, 10, 8]⟩,
  ⟨[68, 26, 0], .iso 1 #[0, 5, 11, 1, 4, 7, 10, 6, 8, 3, 9, 2]⟩,
  ⟨[68, 138, 0], .iso 1 #[0, 5, 11, 1, 3, 6, 9, 7, 2, 4, 10, 8]⟩,
  ⟨[72, 19, 0], .iso 4 #[0, 5, 11, 1, 8, 7, 2, 10, 6, 3, 9, 4]⟩,
  ⟨[72, 22, 0], .iso 4 #[0, 5, 11, 1, 2, 6, 8, 9, 7, 4, 10, 3]⟩,
  ⟨[80, 11, 0], .iso 4 #[0, 5, 11, 1, 7, 8, 3, 6, 10, 2, 9, 4]⟩,
  ⟨[80, 41, 0], .iso 4 #[0, 5, 11, 1, 6, 2, 4, 7, 9, 8, 10, 3]⟩]

private theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part5 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[96, 25, 0], .iso 1 #[0, 5, 11, 1, 7, 4, 3, 8, 6, 10, 9, 2]⟩,
  ⟨[96, 145, 0], .iso 1 #[0, 5, 11, 1, 6, 3, 4, 2, 7, 9, 10, 8]⟩,
  ⟨[129, 38, 0], .iso 3 #[0, 5, 11, 1, 10, 8, 7, 4, 3, 6, 2, 9]⟩,
  ⟨[129, 52, 0], .iso 2 #[0, 5, 11, 1, 10, 3, 7, 2, 8, 6, 4, 9]⟩,
  ⟨[129, 112, 0], .iso 3 #[0, 5, 11, 1, 9, 2, 3, 4, 7, 6, 8, 10]⟩,
  ⟨[130, 37, 0], .iso 3 #[0, 5, 11, 1, 8, 10, 6, 3, 4, 7, 2, 9]⟩,
  ⟨[130, 44, 0], .iso 2 #[0, 5, 11, 1, 3, 10, 6, 8, 2, 7, 4, 9]⟩,
  ⟨[130, 76, 0], .iso 3 #[0, 5, 11, 1, 2, 9, 6, 7, 4, 3, 8, 10]⟩]

private theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part6 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[132, 35, 0], .iso 4 #[0, 5, 11, 1, 8, 7, 10, 2, 3, 6, 4, 9]⟩,
  ⟨[132, 42, 0], .iso 4 #[0, 5, 11, 1, 2, 6, 9, 8, 4, 7, 3, 10]⟩,
  ⟨[136, 38, 0], .iso 1 #[0, 5, 11, 1, 4, 7, 6, 10, 3, 8, 2, 9]⟩,
  ⟨[136, 70, 0], .iso 1 #[0, 5, 11, 1, 3, 6, 7, 9, 4, 2, 8, 10]⟩,
  ⟨[144, 37, 0], .iso 1 #[0, 5, 11, 1, 7, 4, 8, 3, 10, 6, 2, 9]⟩,
  ⟨[144, 97, 0], .iso 1 #[0, 5, 11, 1, 6, 3, 2, 4, 9, 7, 8, 10]⟩,
  ⟨[160, 7, 0], .iso 4 #[0, 5, 11, 1, 7, 8, 6, 3, 2, 10, 4, 9]⟩,
  ⟨[160, 21, 0], .iso 4 #[0, 5, 11, 1, 6, 2, 7, 4, 8, 9, 3, 10]⟩]

private theorem part6Checked :
    part6.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 8 3) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows215_2_1 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, part2Checked, part3Checked, part4Checked, part5Checked, part6Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width215_2_1 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 3 outside neighbors budget masks)
    (hWidths : (List.range 3).map (fun i => residualRootMaskCard 8 (masks i)) = [2, 3, 0]) :
    let H := residualRootGraph 8 3 outside neighbors masks
    (∀ x, 3 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_215
    exactTwelveAtlasCoverage215_2_1 rowsEq rowsChecked

end Erdos151.Order67
