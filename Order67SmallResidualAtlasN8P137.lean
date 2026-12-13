import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat137_0 : Array Nat := #[2137, 2385, 2153, 2401, 2137, 2385, 3209, 882, 2201, 2705, 3113, 2849, 2201, 2705, 3209, 882, 2137, 2385, 2153, 2401, 2137, 2385, 3178, 882, 3113, 2833, 3113, 2849, 2833, 2833, 250, 67]
private theorem r137_0 : insertionInterval 8 (reps8[137]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat137_0 (by decide +kernel)
private def dat137_32 : Array Nat := #[2137, 2705, 2153, 3178, 2137, 2705, 3209, 378, 2201, 2705, 3113, 5041606628798023717718180, 2201, 2705, 3209, 67, 2137, 3178, 2153, 3178, 2137, 3178, 3178, 67, 3113, 474, 3113, 67, 1258, 67, 67, 67]
private theorem r137_32 : insertionInterval 8 (reps8[137]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat137_32 (by decide +kernel)
private def dat137_64 : Array Nat := #[2137, 2385, 2153, 2401, 2137, 2385, 3209, 634, 2201, 3178, 3113, 3178, 2201, 4548103118231181771933820, 3209, 67, 2137, 2385, 2153, 2401, 2137, 2385, 3178, 67, 3113, 730, 3113, 67, 1258, 67, 67, 67]
private theorem r137_64 : insertionInterval 8 (reps8[137]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat137_64 (by decide +kernel)
private def dat137_96 : Array Nat := #[2137, 858, 2153, 858, 2137, 858, 3209, 67, 2201, 858, 3113, 67, 2201, 67, 67, 67, 2137, 858, 2153, 67, 2137, 67, 67, 67, 3113, 67, 67, 67, 67, 67, 67, 67]
private theorem r137_96 : insertionInterval 8 (reps8[137]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat137_96 (by decide +kernel)
private def dat137_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r137_128 : insertionInterval 8 (reps8[137]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat137_128 (by decide +kernel)
private def dat137_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r137_160 : insertionInterval 8 (reps8[137]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat137_160 (by decide +kernel)
private def dat137_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r137_192 : insertionInterval 8 (reps8[137]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat137_192 (by decide +kernel)
private def dat137_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r137_224 : insertionInterval 8 (reps8[137]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat137_224 (by decide +kernel)
private theorem p137 : familyInterval 8 reps8 reps9 137 138 := singleton_family (join_interval (join_interval (join_interval r137_0 r137_32) (join_interval r137_64 r137_96)) (join_interval (join_interval r137_128 r137_160) (join_interval r137_192 r137_224)))
theorem residual_extension_8_137 : familyInterval 8 reps8 reps9 137 138 := p137
#print axioms residual_extension_8_137
end Erdos151.Order67.ResidualAtlas
