import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat28_0 : Array Nat := #[2137, 2705, 2153, 3361, 2137, 2705, 2266, 2770, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r28_0 : insertionInterval 8 (reps8[28]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat28_0 (by decide +kernel)
private def dat28_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r28_32 : insertionInterval 8 (reps8[28]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat28_32 (by decide +kernel)
private def dat28_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r28_64 : insertionInterval 8 (reps8[28]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat28_64 (by decide +kernel)
private def dat28_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r28_96 : insertionInterval 8 (reps8[28]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat28_96 (by decide +kernel)
private def dat28_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r28_128 : insertionInterval 8 (reps8[28]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat28_128 (by decide +kernel)
private def dat28_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r28_160 : insertionInterval 8 (reps8[28]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat28_160 (by decide +kernel)
private def dat28_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r28_192 : insertionInterval 8 (reps8[28]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat28_192 (by decide +kernel)
private def dat28_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r28_224 : insertionInterval 8 (reps8[28]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat28_224 (by decide +kernel)
private theorem p28 : familyInterval 8 reps8 reps9 28 29 := singleton_family (join_interval (join_interval (join_interval r28_0 r28_32) (join_interval r28_64 r28_96)) (join_interval (join_interval r28_128 r28_160) (join_interval r28_192 r28_224)))
theorem residual_extension_8_28 : familyInterval 8 reps8 reps9 28 29 := p28
#print axioms residual_extension_8_28
end Erdos151.Order67.ResidualAtlas
