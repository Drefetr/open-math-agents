import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat64_0 : Array Nat := #[2201, 3601, 2153, 3649, 2201, 3601, 3649, 3649, 2201, 3601, 2217, 1746, 2201, 3601, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_0 : insertionInterval 8 (reps8[64]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat64_0 (by decide +kernel)
private def dat64_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_32 : insertionInterval 8 (reps8[64]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat64_32 (by decide +kernel)
private def dat64_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_64 : insertionInterval 8 (reps8[64]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat64_64 (by decide +kernel)
private def dat64_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_96 : insertionInterval 8 (reps8[64]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat64_96 (by decide +kernel)
private def dat64_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_128 : insertionInterval 8 (reps8[64]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat64_128 (by decide +kernel)
private def dat64_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_160 : insertionInterval 8 (reps8[64]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat64_160 (by decide +kernel)
private def dat64_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_192 : insertionInterval 8 (reps8[64]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat64_192 (by decide +kernel)
private def dat64_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_224 : insertionInterval 8 (reps8[64]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat64_224 (by decide +kernel)
private theorem p64 : familyInterval 8 reps8 reps9 64 65 := singleton_family (join_interval (join_interval (join_interval r64_0 r64_32) (join_interval r64_64 r64_96)) (join_interval (join_interval r64_128 r64_160) (join_interval r64_192 r64_224)))
theorem residual_extension_8_64 : familyInterval 8 reps8 reps9 64 65 := p64
#print axioms residual_extension_8_64
end Erdos151.Order67.ResidualAtlas
