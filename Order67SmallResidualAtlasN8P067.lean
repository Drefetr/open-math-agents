import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat67_0 : Array Nat := #[2105, 2609, 2217, 4470319508939057484404868, 2137, 3153, 2249, 3903649288813747101567076, 2105, 2609, 2217, 4470342489989919321163876, 3601, 3601, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r67_0 : insertionInterval 8 (reps8[67]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat67_0 (by decide +kernel)
private def dat67_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r67_32 : insertionInterval 8 (reps8[67]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat67_32 (by decide +kernel)
private def dat67_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r67_64 : insertionInterval 8 (reps8[67]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat67_64 (by decide +kernel)
private def dat67_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r67_96 : insertionInterval 8 (reps8[67]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat67_96 (by decide +kernel)
private def dat67_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r67_128 : insertionInterval 8 (reps8[67]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat67_128 (by decide +kernel)
private def dat67_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r67_160 : insertionInterval 8 (reps8[67]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat67_160 (by decide +kernel)
private def dat67_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r67_192 : insertionInterval 8 (reps8[67]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat67_192 (by decide +kernel)
private def dat67_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r67_224 : insertionInterval 8 (reps8[67]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat67_224 (by decide +kernel)
private theorem p67 : familyInterval 8 reps8 reps9 67 68 := singleton_family (join_interval (join_interval (join_interval r67_0 r67_32) (join_interval r67_64 r67_96)) (join_interval (join_interval r67_128 r67_160) (join_interval r67_192 r67_224)))
theorem residual_extension_8_67 : familyInterval 8 reps8 reps9 67 68 := p67
#print axioms residual_extension_8_67
end Erdos151.Order67.ResidualAtlas
