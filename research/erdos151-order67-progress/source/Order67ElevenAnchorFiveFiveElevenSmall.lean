import Order67ElevenAnchorFiveFiveElevenBlock0
import Order67ElevenAnchorFiveFiveElevenBlock1
import Order67ElevenAnchorFiveFiveElevenBlock2
import Order67ElevenAnchorFiveFiveElevenBlock3

/-! Assemble the four ordinary-link mask blocks at atlas label eleven. -/
namespace Erdos151.Order67

theorem eleven_five_five_check_11_small :
    elevenFiveFiveSmallProfiles.all (fun sizes =>
      !(elevenFiveFiveSearch (elevenAtlasResidualRow (z := 5) (atlasLevel5Rows[11]?.getD #[])) sizes)) = true := by
  refine eleven_five_five_small_of_blocks 11 ?_
  intro block
  have hBlock : block = 0 ∨ block = 1 ∨ block = 2 ∨ block = 3 :=
    (by decide +kernel : ∀ b : Fin 4, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) block
  rcases hBlock with rfl | rfl | rfl | rfl
  · exact eleven_five_five_11_block_0
  · exact eleven_five_five_11_block_1
  · exact eleven_five_five_11_block_2
  · exact eleven_five_five_11_block_3

end Erdos151.Order67
