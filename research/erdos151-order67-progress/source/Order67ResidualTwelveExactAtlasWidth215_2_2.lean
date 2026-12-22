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
  ⟨[7, 160, 0], .iso 4 #[0, 11, 5, 1, 7, 8, 6, 3, 2, 10, 4, 9]⟩,
  ⟨[11, 80, 0], .iso 4 #[0, 11, 5, 1, 7, 8, 3, 6, 10, 2, 9, 4]⟩,
  ⟨[19, 72, 0], .iso 4 #[0, 11, 5, 1, 8, 7, 2, 10, 6, 3, 9, 4]⟩,
  ⟨[21, 160, 0], .iso 4 #[0, 11, 5, 1, 6, 2, 7, 4, 8, 9, 3, 10]⟩,
  ⟨[22, 72, 0], .iso 4 #[0, 11, 5, 1, 2, 6, 8, 9, 7, 4, 10, 3]⟩,
  ⟨[25, 66, 0], .iso 3 #[0, 11, 5, 1, 8, 10, 3, 6, 7, 4, 9, 2]⟩,
  ⟨[25, 96, 0], .iso 1 #[0, 11, 5, 1, 7, 4, 3, 8, 6, 10, 9, 2]⟩,
  ⟨[26, 65, 0], .iso 3 #[0, 11, 5, 1, 10, 8, 4, 7, 6, 3, 9, 2]⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[26, 68, 0], .iso 1 #[0, 11, 5, 1, 4, 7, 10, 6, 8, 3, 9, 2]⟩,
  ⟨[28, 66, 0], .iso 2 #[0, 11, 5, 1, 3, 10, 8, 6, 7, 2, 9, 4]⟩,
  ⟨[35, 132, 0], .iso 4 #[0, 11, 5, 1, 8, 7, 10, 2, 3, 6, 4, 9]⟩,
  ⟨[37, 130, 0], .iso 3 #[0, 11, 5, 1, 8, 10, 6, 3, 4, 7, 2, 9]⟩,
  ⟨[37, 144, 0], .iso 1 #[0, 11, 5, 1, 7, 4, 8, 3, 10, 6, 2, 9]⟩,
  ⟨[38, 129, 0], .iso 3 #[0, 11, 5, 1, 10, 8, 7, 4, 3, 6, 2, 9]⟩,
  ⟨[38, 136, 0], .iso 1 #[0, 11, 5, 1, 4, 7, 6, 10, 3, 8, 2, 9]⟩,
  ⟨[41, 80, 0], .iso 4 #[0, 11, 5, 1, 6, 2, 4, 7, 9, 8, 10, 3]⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part2 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[42, 132, 0], .iso 4 #[0, 11, 5, 1, 2, 6, 9, 8, 4, 7, 3, 10]⟩,
  ⟨[44, 130, 0], .iso 2 #[0, 11, 5, 1, 3, 10, 6, 8, 2, 7, 4, 9]⟩,
  ⟨[52, 129, 0], .iso 2 #[0, 11, 5, 1, 10, 3, 7, 2, 8, 6, 4, 9]⟩,
  ⟨[56, 65, 0], .iso 2 #[0, 11, 5, 1, 10, 3, 2, 7, 6, 8, 9, 4]⟩,
  ⟨[67, 24, 0], .iso 2 #[0, 11, 5, 1, 8, 7, 3, 9, 10, 4, 6, 2]⟩,
  ⟨[70, 24, 0], .iso 3 #[0, 11, 5, 1, 3, 7, 8, 9, 10, 2, 6, 4]⟩,
  ⟨[70, 136, 0], .iso 1 #[0, 11, 5, 1, 3, 6, 7, 9, 4, 2, 8, 10]⟩,
  ⟨[73, 18, 0], .iso 1 #[0, 11, 5, 1, 8, 10, 2, 7, 9, 4, 6, 3]⟩]

private theorem part2Checked :
    part2.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part3 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[73, 48, 0], .iso 3 #[0, 11, 5, 1, 6, 4, 2, 8, 9, 10, 7, 3]⟩,
  ⟨[76, 18, 0], .iso 1 #[0, 11, 5, 1, 2, 9, 8, 6, 10, 3, 7, 4]⟩,
  ⟨[76, 130, 0], .iso 3 #[0, 11, 5, 1, 2, 9, 6, 7, 4, 3, 8, 10]⟩,
  ⟨[82, 9, 0], .iso 1 #[0, 11, 5, 1, 10, 8, 4, 9, 7, 2, 6, 3]⟩,
  ⟨[82, 12, 0], .iso 3 #[0, 11, 5, 1, 4, 6, 10, 9, 8, 2, 7, 3]⟩,
  ⟨[84, 10, 0], .iso 4 #[0, 11, 5, 1, 3, 10, 7, 9, 8, 4, 6, 2]⟩,
  ⟨[97, 24, 0], .iso 3 #[0, 11, 5, 1, 7, 3, 2, 10, 9, 8, 6, 4]⟩,
  ⟨[97, 144, 0], .iso 1 #[0, 11, 5, 1, 6, 3, 2, 4, 9, 7, 8, 10]⟩]

private theorem part3Checked :
    part3.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part4 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[104, 17, 0], .iso 4 #[0, 11, 5, 1, 10, 3, 4, 8, 9, 7, 6, 2]⟩,
  ⟨[112, 9, 0], .iso 1 #[0, 11, 5, 1, 9, 2, 3, 10, 6, 8, 7, 4]⟩,
  ⟨[112, 129, 0], .iso 3 #[0, 11, 5, 1, 9, 2, 3, 4, 7, 6, 8, 10]⟩,
  ⟨[131, 36, 0], .iso 2 #[0, 11, 5, 1, 8, 7, 9, 3, 4, 10, 2, 6]⟩,
  ⟨[133, 34, 0], .iso 1 #[0, 11, 5, 1, 8, 10, 7, 2, 4, 9, 3, 6]⟩,
  ⟨[133, 48, 0], .iso 3 #[0, 11, 5, 1, 6, 4, 8, 2, 10, 9, 3, 7]⟩,
  ⟨[138, 36, 0], .iso 3 #[0, 11, 5, 1, 3, 7, 9, 8, 2, 10, 4, 6]⟩,
  ⟨[138, 68, 0], .iso 1 #[0, 11, 5, 1, 3, 6, 9, 7, 2, 4, 10, 8]⟩]

private theorem part4Checked :
    part4.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part5 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[140, 34, 0], .iso 1 #[0, 11, 5, 1, 2, 9, 6, 8, 3, 10, 4, 7]⟩,
  ⟨[140, 66, 0], .iso 3 #[0, 11, 5, 1, 2, 9, 7, 6, 3, 4, 10, 8]⟩,
  ⟨[145, 36, 0], .iso 3 #[0, 11, 5, 1, 7, 3, 10, 2, 8, 9, 4, 6]⟩,
  ⟨[145, 96, 0], .iso 1 #[0, 11, 5, 1, 6, 3, 4, 2, 7, 9, 10, 8]⟩,
  ⟨[148, 33, 0], .iso 4 #[0, 11, 5, 1, 10, 3, 8, 4, 7, 9, 2, 6]⟩,
  ⟨[162, 5, 0], .iso 1 #[0, 11, 5, 1, 10, 8, 9, 4, 2, 7, 3, 6]⟩,
  ⟨[162, 12, 0], .iso 3 #[0, 11, 5, 1, 4, 6, 9, 10, 2, 8, 3, 7]⟩,
  ⟨[168, 6, 0], .iso 4 #[0, 11, 5, 1, 3, 10, 9, 7, 4, 8, 2, 6]⟩]

private theorem part5Checked :
    part5.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part6 : List (ResidualTwelveAtlasRow 8 3) := [
  ⟨[176, 5, 0], .iso 1 #[0, 11, 5, 1, 9, 2, 10, 3, 8, 6, 4, 7]⟩,
  ⟨[176, 65, 0], .iso 3 #[0, 11, 5, 1, 9, 2, 4, 3, 6, 7, 10, 8]⟩,
  ⟨[193, 48, 0], .iso 2 #[0, 11, 5, 1, 6, 2, 3, 4, 10, 9, 8, 7]⟩,
  ⟨[194, 12, 0], .iso 2 #[0, 11, 5, 1, 2, 6, 10, 9, 3, 4, 7, 8]⟩,
  ⟨[196, 10, 0], .iso 4 #[0, 11, 5, 1, 4, 9, 6, 10, 2, 3, 7, 8]⟩,
  ⟨[200, 6, 0], .iso 4 #[0, 11, 5, 1, 4, 9, 10, 6, 3, 2, 8, 7]⟩,
  ⟨[208, 33, 0], .iso 4 #[0, 11, 5, 1, 9, 4, 2, 3, 6, 10, 8, 7]⟩,
  ⟨[224, 17, 0], .iso 4 #[0, 11, 5, 1, 9, 4, 3, 2, 10, 6, 7, 8]⟩]

private theorem part6Checked :
    part6.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 8 3) := part0 ++ part1 ++ part2 ++ part3 ++ part4 ++ part5 ++ part6

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows215_2_2 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 8 3 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, part2Checked, part3Checked, part4Checked, part5Checked, part6Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width215_2_2 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 8 3 outside neighbors budget masks)
    (hWidths : (List.range 3).map (fun i => residualRootMaskCard 8 (masks i)) = [3, 2, 0]) :
    let H := residualRootGraph 8 3 outside neighbors masks
    (∀ x, 3 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_215
    exactTwelveAtlasCoverage215_2_2 rowsEq rowsChecked

end Erdos151.Order67
