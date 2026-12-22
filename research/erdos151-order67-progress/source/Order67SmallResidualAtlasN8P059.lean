import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat59_0 : Array Nat := #[2201, 2641, 2217, 3649, 2201, 2641, 3649, 3649, 2201, 2458, 2217, 2474, 2201, 2458, 442, 378, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_0 : insertionInterval 8 (reps8[59]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat59_0 (by decide +kernel)
private def dat59_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_32 : insertionInterval 8 (reps8[59]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat59_32 (by decide +kernel)
private def dat59_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_64 : insertionInterval 8 (reps8[59]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat59_64 (by decide +kernel)
private def dat59_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_96 : insertionInterval 8 (reps8[59]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat59_96 (by decide +kernel)
private def dat59_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_128 : insertionInterval 8 (reps8[59]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat59_128 (by decide +kernel)
private def dat59_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_160 : insertionInterval 8 (reps8[59]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat59_160 (by decide +kernel)
private def dat59_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_192 : insertionInterval 8 (reps8[59]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat59_192 (by decide +kernel)
private def dat59_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r59_224 : insertionInterval 8 (reps8[59]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat59_224 (by decide +kernel)
private theorem p59 : familyInterval 8 reps8 reps9 59 60 := singleton_family (join_interval (join_interval (join_interval r59_0 r59_32) (join_interval r59_64 r59_96)) (join_interval (join_interval r59_128 r59_160) (join_interval r59_192 r59_224)))
theorem residual_extension_8_59 : familyInterval 8 reps8 reps9 59 60 := p59
#print axioms residual_extension_8_59
end Erdos151.Order67.ResidualAtlas
