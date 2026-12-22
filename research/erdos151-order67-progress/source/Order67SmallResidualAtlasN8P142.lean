import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat142_0 : Array Nat := #[2137, 3153, 2153, 3169, 2137, 3153, 2441, 2945, 2201, 2705, 2345, 2849, 2201, 2705, 2441, 2945, 2137, 3153, 2153, 3169, 2137, 3153, 1146, 1146, 2345, 2849, 2345, 2849, 3162, 938, 250, 67]
private theorem r142_0 : insertionInterval 8 (reps8[142]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat142_0 (by decide +kernel)
private def dat142_32 : Array Nat := #[2137, 3153, 2153, 3169, 2137, 3153, 1146, 1146, 2201, 2705, 3162, 922, 2201, 2705, 378, 67, 2137, 3153, 2153, 3169, 2137, 3153, 1146, 67, 3162, 3191170284371524486434956, 474, 67, 3162, 67, 67, 67]
private theorem r142_32 : insertionInterval 8 (reps8[142]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat142_32 (by decide +kernel)
private def dat142_64 : Array Nat := #[2137, 3153, 2153, 3169, 2137, 3153, 2441, 1146, 2201, 3162, 2345, 3178, 2201, 3162, 2441, 67, 2137, 3153, 2153, 3169, 2137, 3153, 1146, 67, 2345, 730, 2345, 67, 730, 67, 67, 67]
private theorem r142_64 : insertionInterval 8 (reps8[142]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat142_64 (by decide +kernel)
private def dat142_96 : Array Nat := #[2137, 3153, 2153, 3169, 2137, 3153, 1146, 67, 2201, 3162, 858, 67, 2201, 67, 67, 67, 2137, 3153, 2153, 67, 2137, 67, 67, 67, 730, 67, 67, 67, 67, 67, 67, 67]
private theorem r142_96 : insertionInterval 8 (reps8[142]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat142_96 (by decide +kernel)
private def dat142_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r142_128 : insertionInterval 8 (reps8[142]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat142_128 (by decide +kernel)
private def dat142_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r142_160 : insertionInterval 8 (reps8[142]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat142_160 (by decide +kernel)
private def dat142_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r142_192 : insertionInterval 8 (reps8[142]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat142_192 (by decide +kernel)
private def dat142_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r142_224 : insertionInterval 8 (reps8[142]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat142_224 (by decide +kernel)
private theorem p142 : familyInterval 8 reps8 reps9 142 143 := singleton_family (join_interval (join_interval (join_interval r142_0 r142_32) (join_interval r142_64 r142_96)) (join_interval (join_interval r142_128 r142_160) (join_interval r142_192 r142_224)))
theorem residual_extension_8_142 : familyInterval 8 reps8 reps9 142 143 := p142
#print axioms residual_extension_8_142
end Erdos151.Order67.ResidualAtlas
