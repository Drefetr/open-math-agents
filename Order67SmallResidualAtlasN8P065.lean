import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat65_0 : Array Nat := #[2217, 2225, 2217, 3649, 2633, 3153, 2633, 3649, 2217, 2225, 2217, 442, 2474, 2482, 2474, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_0 : insertionInterval 8 (reps8[65]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat65_0 (by decide +kernel)
private def dat65_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_32 : insertionInterval 8 (reps8[65]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat65_32 (by decide +kernel)
private def dat65_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_64 : insertionInterval 8 (reps8[65]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat65_64 (by decide +kernel)
private def dat65_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_96 : insertionInterval 8 (reps8[65]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat65_96 (by decide +kernel)
private def dat65_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_128 : insertionInterval 8 (reps8[65]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat65_128 (by decide +kernel)
private def dat65_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_160 : insertionInterval 8 (reps8[65]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat65_160 (by decide +kernel)
private def dat65_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_192 : insertionInterval 8 (reps8[65]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat65_192 (by decide +kernel)
private def dat65_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_224 : insertionInterval 8 (reps8[65]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat65_224 (by decide +kernel)
private theorem p65 : familyInterval 8 reps8 reps9 65 66 := singleton_family (join_interval (join_interval (join_interval r65_0 r65_32) (join_interval r65_64 r65_96)) (join_interval (join_interval r65_128 r65_160) (join_interval r65_192 r65_224)))
theorem residual_extension_8_65 : familyInterval 8 reps8 reps9 65 66 := p65
#print axioms residual_extension_8_65
end Erdos151.Order67.ResidualAtlas
