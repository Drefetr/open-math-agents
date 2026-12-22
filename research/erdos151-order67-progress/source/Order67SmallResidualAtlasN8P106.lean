import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat106_0 : Array Nat := #[2201, 3153, 2217, 2657, 2201, 3153, 2458, 3282, 2201, 3345, 2217, 746, 2201, 3345, 2458, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r106_0 : insertionInterval 8 (reps8[106]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat106_0 (by decide +kernel)
private def dat106_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r106_32 : insertionInterval 8 (reps8[106]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat106_32 (by decide +kernel)
private def dat106_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r106_64 : insertionInterval 8 (reps8[106]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat106_64 (by decide +kernel)
private def dat106_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r106_96 : insertionInterval 8 (reps8[106]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat106_96 (by decide +kernel)
private def dat106_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r106_128 : insertionInterval 8 (reps8[106]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat106_128 (by decide +kernel)
private def dat106_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r106_160 : insertionInterval 8 (reps8[106]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat106_160 (by decide +kernel)
private def dat106_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r106_192 : insertionInterval 8 (reps8[106]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat106_192 (by decide +kernel)
private def dat106_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r106_224 : insertionInterval 8 (reps8[106]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat106_224 (by decide +kernel)
private theorem p106 : familyInterval 8 reps8 reps9 106 107 := singleton_family (join_interval (join_interval (join_interval r106_0 r106_32) (join_interval r106_64 r106_96)) (join_interval (join_interval r106_128 r106_160) (join_interval r106_192 r106_224)))
theorem residual_extension_8_106 : familyInterval 8 reps8 reps9 106 107 := p106
#print axioms residual_extension_8_106
end Erdos151.Order67.ResidualAtlas
