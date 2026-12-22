import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat131_0 : Array Nat := #[2137, 2257, 2153, 2273, 2137, 2257, 2825, 1266, 2329, 3217, 2601, 3233, 2329, 3217, 2825, 1266, 2137, 2394, 2153, 2666, 2137, 2394, 2825, 250, 2329, 3826182155268434273243276, 2601, 3341721688430409230125172, 2329, 3946175410753875343313012, 2825, 67]
private theorem r131_0 : insertionInterval 8 (reps8[131]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat131_0 (by decide +kernel)
private def dat131_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r131_32 : insertionInterval 8 (reps8[131]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat131_32 (by decide +kernel)
private def dat131_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r131_64 : insertionInterval 8 (reps8[131]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat131_64 (by decide +kernel)
private def dat131_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r131_96 : insertionInterval 8 (reps8[131]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat131_96 (by decide +kernel)
private def dat131_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r131_128 : insertionInterval 8 (reps8[131]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat131_128 (by decide +kernel)
private def dat131_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r131_160 : insertionInterval 8 (reps8[131]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat131_160 (by decide +kernel)
private def dat131_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r131_192 : insertionInterval 8 (reps8[131]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat131_192 (by decide +kernel)
private def dat131_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r131_224 : insertionInterval 8 (reps8[131]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat131_224 (by decide +kernel)
private theorem p131 : familyInterval 8 reps8 reps9 131 132 := singleton_family (join_interval (join_interval (join_interval r131_0 r131_32) (join_interval r131_64 r131_96)) (join_interval (join_interval r131_128 r131_160) (join_interval r131_192 r131_224)))
theorem residual_extension_8_131 : familyInterval 8 reps8 reps9 131 132 := p131
#print axioms residual_extension_8_131
end Erdos151.Order67.ResidualAtlas
