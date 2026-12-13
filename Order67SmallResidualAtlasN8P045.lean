import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat45_0 : Array Nat := #[2137, 3282, 2153, 3298, 2137, 3282, 250, 250, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r45_0 : insertionInterval 8 (reps8[45]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat45_0 (by decide +kernel)
private def dat45_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r45_32 : insertionInterval 8 (reps8[45]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat45_32 (by decide +kernel)
private def dat45_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r45_64 : insertionInterval 8 (reps8[45]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat45_64 (by decide +kernel)
private def dat45_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r45_96 : insertionInterval 8 (reps8[45]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat45_96 (by decide +kernel)
private def dat45_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r45_128 : insertionInterval 8 (reps8[45]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat45_128 (by decide +kernel)
private def dat45_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r45_160 : insertionInterval 8 (reps8[45]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat45_160 (by decide +kernel)
private def dat45_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r45_192 : insertionInterval 8 (reps8[45]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat45_192 (by decide +kernel)
private def dat45_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r45_224 : insertionInterval 8 (reps8[45]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat45_224 (by decide +kernel)
private theorem p45 : familyInterval 8 reps8 reps9 45 46 := singleton_family (join_interval (join_interval (join_interval r45_0 r45_32) (join_interval r45_64 r45_96)) (join_interval (join_interval r45_128 r45_160) (join_interval r45_192 r45_224)))
theorem residual_extension_8_45 : familyInterval 8 reps8 reps9 45 46 := p45
#print axioms residual_extension_8_45
end Erdos151.Order67.ResidualAtlas
