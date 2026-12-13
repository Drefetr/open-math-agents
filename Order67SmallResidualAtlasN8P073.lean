import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat73_0 : Array Nat := #[2137, 3601, 2217, 3617, 2137, 3601, 2377, 3666, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r73_0 : insertionInterval 8 (reps8[73]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat73_0 (by decide +kernel)
private def dat73_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r73_32 : insertionInterval 8 (reps8[73]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat73_32 (by decide +kernel)
private def dat73_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r73_64 : insertionInterval 8 (reps8[73]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat73_64 (by decide +kernel)
private def dat73_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r73_96 : insertionInterval 8 (reps8[73]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat73_96 (by decide +kernel)
private def dat73_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r73_128 : insertionInterval 8 (reps8[73]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat73_128 (by decide +kernel)
private def dat73_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r73_160 : insertionInterval 8 (reps8[73]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat73_160 (by decide +kernel)
private def dat73_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r73_192 : insertionInterval 8 (reps8[73]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat73_192 (by decide +kernel)
private def dat73_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r73_224 : insertionInterval 8 (reps8[73]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat73_224 (by decide +kernel)
private theorem p73 : familyInterval 8 reps8 reps9 73 74 := singleton_family (join_interval (join_interval (join_interval r73_0 r73_32) (join_interval r73_64 r73_96)) (join_interval (join_interval r73_128 r73_160) (join_interval r73_192 r73_224)))
theorem residual_extension_8_73 : familyInterval 8 reps8 reps9 73 74 := p73
#print axioms residual_extension_8_73
end Erdos151.Order67.ResidualAtlas
