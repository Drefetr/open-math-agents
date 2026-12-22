import Order67ElevenAnchorFiveFourOneTwo

/-! Local private-mask exclusions for three five-vertex residual records. -/

namespace Erdos151.Order67

def elevenFiveFourMaskA : Fin 11 → Nat := fun i => #[27,5,6,0,0,0,0,0,0,0,0][i.val]!
def elevenFiveFourMaskB : Fin 11 → Nat := fun i => #[29,3,6,0,0,0,0,0,0,0,0][i.val]!
def elevenFiveFourMaskC : Fin 11 → Nat := fun i => #[30,3,5,0,0,0,0,0,0,0,0][i.val]!

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_mask_a_no_local :
    elevenLocalPrivateChoices (n := 1) elevenFiveFourAtlasRows elevenFiveFourMaskA 0 = [] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_mask_b_no_local :
    elevenLocalPrivateChoices (n := 1) elevenFiveFourAtlasRows elevenFiveFourMaskB 0 = [] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem eleven_five_four_mask_c_no_local :
    elevenLocalPrivateChoices (n := 1) elevenFiveFourAtlasRows elevenFiveFourMaskC 0 = [] := by
  decide +kernel

end Erdos151.Order67
