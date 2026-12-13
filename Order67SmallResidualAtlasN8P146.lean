import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat146_0 : Array Nat := #[2105, 3121, 2153, 3169, 2329, 4321733465941114738968708, 2249, 4321777682159110675071076, 2105, 3121, 2441, 378, 2329, 4350235849382638935638100, 2441, 378, 2105, 3121, 2153, 3169, 2329, 490, 442, 442, 2105, 3121, 378, 378, 2329, 490, 250, 67]
private theorem r146_0 : insertionInterval 8 (reps8[146]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat146_0 (by decide +kernel)
private def dat146_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r146_32 : insertionInterval 8 (reps8[146]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat146_32 (by decide +kernel)
private def dat146_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r146_64 : insertionInterval 8 (reps8[146]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat146_64 (by decide +kernel)
private def dat146_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r146_96 : insertionInterval 8 (reps8[146]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat146_96 (by decide +kernel)
private def dat146_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r146_128 : insertionInterval 8 (reps8[146]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat146_128 (by decide +kernel)
private def dat146_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r146_160 : insertionInterval 8 (reps8[146]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat146_160 (by decide +kernel)
private def dat146_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r146_192 : insertionInterval 8 (reps8[146]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat146_192 (by decide +kernel)
private def dat146_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r146_224 : insertionInterval 8 (reps8[146]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat146_224 (by decide +kernel)
private theorem p146 : familyInterval 8 reps8 reps9 146 147 := singleton_family (join_interval (join_interval (join_interval r146_0 r146_32) (join_interval r146_64 r146_96)) (join_interval (join_interval r146_128 r146_160) (join_interval r146_192 r146_224)))
theorem residual_extension_8_146 : familyInterval 8 reps8 reps9 146 147 := p146
#print axioms residual_extension_8_146
end Erdos151.Order67.ResidualAtlas
