import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat97_0 : Array Nat := #[2201, 2657, 2657, 2657, 2201, 2770, 698, 698, 2201, 730, 2730, 730, 2201, 730, 698, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r97_0 : insertionInterval 8 (reps8[97]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat97_0 (by decide +kernel)
private def dat97_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r97_32 : insertionInterval 8 (reps8[97]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat97_32 (by decide +kernel)
private def dat97_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r97_64 : insertionInterval 8 (reps8[97]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat97_64 (by decide +kernel)
private def dat97_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r97_96 : insertionInterval 8 (reps8[97]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat97_96 (by decide +kernel)
private def dat97_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r97_128 : insertionInterval 8 (reps8[97]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat97_128 (by decide +kernel)
private def dat97_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r97_160 : insertionInterval 8 (reps8[97]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat97_160 (by decide +kernel)
private def dat97_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r97_192 : insertionInterval 8 (reps8[97]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat97_192 (by decide +kernel)
private def dat97_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r97_224 : insertionInterval 8 (reps8[97]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat97_224 (by decide +kernel)
private theorem p97 : familyInterval 8 reps8 reps9 97 98 := singleton_family (join_interval (join_interval (join_interval r97_0 r97_32) (join_interval r97_64 r97_96)) (join_interval (join_interval r97_128 r97_160) (join_interval r97_192 r97_224)))
theorem residual_extension_8_97 : familyInterval 8 reps8 reps9 97 98 := p97
#print axioms residual_extension_8_97
end Erdos151.Order67.ResidualAtlas
