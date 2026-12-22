import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat68_0 : Array Nat := #[2105, 2609, 2345, 3874, 2201, 3601, 2249, 3719639233645459204048972, 2105, 2609, 2345, 2738, 2201, 3601, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r68_0 : insertionInterval 8 (reps8[68]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat68_0 (by decide +kernel)
private def dat68_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r68_32 : insertionInterval 8 (reps8[68]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat68_32 (by decide +kernel)
private def dat68_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r68_64 : insertionInterval 8 (reps8[68]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat68_64 (by decide +kernel)
private def dat68_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r68_96 : insertionInterval 8 (reps8[68]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat68_96 (by decide +kernel)
private def dat68_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r68_128 : insertionInterval 8 (reps8[68]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat68_128 (by decide +kernel)
private def dat68_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r68_160 : insertionInterval 8 (reps8[68]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat68_160 (by decide +kernel)
private def dat68_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r68_192 : insertionInterval 8 (reps8[68]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat68_192 (by decide +kernel)
private def dat68_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r68_224 : insertionInterval 8 (reps8[68]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat68_224 (by decide +kernel)
private theorem p68 : familyInterval 8 reps8 reps9 68 69 := singleton_family (join_interval (join_interval (join_interval r68_0 r68_32) (join_interval r68_64 r68_96)) (join_interval (join_interval r68_128 r68_160) (join_interval r68_192 r68_224)))
theorem residual_extension_8_68 : familyInterval 8 reps8 reps9 68 69 := p68
#print axioms residual_extension_8_68
end Erdos151.Order67.ResidualAtlas
