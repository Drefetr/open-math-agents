import Order67ResidualTwelveExactAtlasData
import Order67TenResidueRootedNumeric56A
import Order67ResidualRootPairTables

/-! Atlas witnesses for one already enumerated exact width case. -/
namespace Erdos151.Order67

open SimpleGraph TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private abbrev outside := atlasLevel7Rows[56]?.getD #[]
private abbrev neighbors := atlasLevel4Rows[1]?.getD #[]

private def part0 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[14, 22, 24, 96], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[14, 22, 96, 24], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[14, 100, 18, 18], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 14, 24, 96], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 14, 96, 24], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[22, 100, 10, 10], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 38, 68, 68], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[26, 70, 36, 36], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

private theorem part0Checked :
    part0.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def part1 : List (ResidualTwelveAtlasRow 7 4) := [
  ⟨[38, 26, 68, 68], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 70, 24, 96], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[38, 70, 96, 24], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 26, 36, 36], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 38, 24, 96], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[70, 38, 96, 24], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 14, 18, 18], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩,
  ⟨[100, 22, 10, 10], .independent {some (.inl 0), some (.inl 1), some (.inl 2), some (.inr 0)}⟩]

private theorem part1Checked :
    part1.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  decide +kernel

private def rows : List (ResidualTwelveAtlasRow 7 4) := part0 ++ part1

private theorem rowsEq : rows.map ResidualTwelveAtlasRow.masks = exactTwelveAtlasRows56_1_0 := by
  decide +kernel

private theorem rowsChecked :
    rows.all (residualTwelveAtlasRowCheck 7 4 outside neighbors residualTwelveExactAtlasRows) = true := by
  simp only [rows, List.all_append, part0Checked, part1Checked, Bool.true_and]

/-- All physically allowed cuts in this width case have a checked atlas image. -/
theorem residual_twelve_exact_atlas_width56_1_0 {budget : Nat} {masks : Nat → Nat}
    (model : ResidualRootCutModel 7 4 outside neighbors budget masks)
    (hWidths : (List.range 4).map (fun i => residualRootMaskCard 7 (masks i)) = [3, 3, 2, 2]) :
    let H := residualRootGraph 7 4 outside neighbors masks
    (∀ x, 4 ≤ H.degree x) → Hᶜ.CliqueFree 4 →
    ∃ B ∈ residualTwelveAtlasGraphs residualTwelveExactAtlasRows, Nonempty (H ≃g B) :=
  residual_twelve_atlas_width_sound _ _ _ model hWidths residual_root_pair_tables_56
    exactTwelveAtlasCoverage56_1_0 rowsEq rowsChecked

end Erdos151.Order67
