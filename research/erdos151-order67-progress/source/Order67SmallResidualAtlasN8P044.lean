import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat44_0 : Array Nat := #[2105, 2353, 2249, 3265, 2249, 3265, 2249, 3265, 2105, 2353, 2362, 2866, 2362, 2866, 378, 378, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_0 : insertionInterval 8 (reps8[44]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat44_0 (by decide +kernel)
private def dat44_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_32 : insertionInterval 8 (reps8[44]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat44_32 (by decide +kernel)
private def dat44_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_64 : insertionInterval 8 (reps8[44]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat44_64 (by decide +kernel)
private def dat44_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_96 : insertionInterval 8 (reps8[44]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat44_96 (by decide +kernel)
private def dat44_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_128 : insertionInterval 8 (reps8[44]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat44_128 (by decide +kernel)
private def dat44_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_160 : insertionInterval 8 (reps8[44]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat44_160 (by decide +kernel)
private def dat44_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_192 : insertionInterval 8 (reps8[44]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat44_192 (by decide +kernel)
private def dat44_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_224 : insertionInterval 8 (reps8[44]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat44_224 (by decide +kernel)
private theorem p44 : familyInterval 8 reps8 reps9 44 45 := singleton_family (join_interval (join_interval (join_interval r44_0 r44_32) (join_interval r44_64 r44_96)) (join_interval (join_interval r44_128 r44_160) (join_interval r44_192 r44_224)))
theorem residual_extension_8_44 : familyInterval 8 reps8 reps9 44 45 := p44
#print axioms residual_extension_8_44
end Erdos151.Order67.ResidualAtlas
