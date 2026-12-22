import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat119_0 : Array Nat := #[2137, 2705, 2153, 3169, 2137, 2705, 378, 378, 2329, 2705, 2345, 3233, 2329, 2705, 378, 378, 2137, 3169, 2153, 3169, 2137, 730, 378, 250, 2329, 730, 2345, 730, 2329, 730, 378, 67]
private theorem r119_0 : insertionInterval 8 (reps8[119]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat119_0 (by decide +kernel)
private def dat119_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r119_32 : insertionInterval 8 (reps8[119]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat119_32 (by decide +kernel)
private def dat119_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r119_64 : insertionInterval 8 (reps8[119]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat119_64 (by decide +kernel)
private def dat119_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r119_96 : insertionInterval 8 (reps8[119]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat119_96 (by decide +kernel)
private def dat119_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r119_128 : insertionInterval 8 (reps8[119]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat119_128 (by decide +kernel)
private def dat119_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r119_160 : insertionInterval 8 (reps8[119]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat119_160 (by decide +kernel)
private def dat119_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r119_192 : insertionInterval 8 (reps8[119]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat119_192 (by decide +kernel)
private def dat119_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r119_224 : insertionInterval 8 (reps8[119]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat119_224 (by decide +kernel)
private theorem p119 : familyInterval 8 reps8 reps9 119 120 := singleton_family (join_interval (join_interval (join_interval r119_0 r119_32) (join_interval r119_64 r119_96)) (join_interval (join_interval r119_128 r119_160) (join_interval r119_192 r119_224)))
theorem residual_extension_8_119 : familyInterval 8 reps8 reps9 119 120 := p119
#print axioms residual_extension_8_119
end Erdos151.Order67.ResidualAtlas
