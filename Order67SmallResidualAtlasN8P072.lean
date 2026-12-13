import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat72_0 : Array Nat := #[2137, 2161, 2441, 3970, 2137, 250, 2441, 250, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r72_0 : insertionInterval 8 (reps8[72]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat72_0 (by decide +kernel)
private def dat72_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r72_32 : insertionInterval 8 (reps8[72]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat72_32 (by decide +kernel)
private def dat72_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r72_64 : insertionInterval 8 (reps8[72]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat72_64 (by decide +kernel)
private def dat72_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r72_96 : insertionInterval 8 (reps8[72]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat72_96 (by decide +kernel)
private def dat72_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r72_128 : insertionInterval 8 (reps8[72]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat72_128 (by decide +kernel)
private def dat72_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r72_160 : insertionInterval 8 (reps8[72]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat72_160 (by decide +kernel)
private def dat72_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r72_192 : insertionInterval 8 (reps8[72]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat72_192 (by decide +kernel)
private def dat72_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r72_224 : insertionInterval 8 (reps8[72]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat72_224 (by decide +kernel)
private theorem p72 : familyInterval 8 reps8 reps9 72 73 := singleton_family (join_interval (join_interval (join_interval r72_0 r72_32) (join_interval r72_64 r72_96)) (join_interval (join_interval r72_128 r72_160) (join_interval r72_192 r72_224)))
theorem residual_extension_8_72 : familyInterval 8 reps8 reps9 72 73 := p72
#print axioms residual_extension_8_72
end Erdos151.Order67.ResidualAtlas
