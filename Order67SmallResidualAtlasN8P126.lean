import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat126_0 : Array Nat := #[2137, 2385, 2217, 2721, 2137, 2385, 3145, 1263271885599085481404612, 2217, 2833, 2217, 2721, 3209, 2833, 3209, 2081401664112312371583052, 2137, 2385, 3145, 2849, 2137, 2385, 3145, 2688216567425349949986892, 2833, 2833, 2849, 2849, 2833, 2833, 250, 67]
private theorem r126_0 : insertionInterval 8 (reps8[126]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat126_0 (by decide +kernel)
private def dat126_32 : Array Nat := #[2137, 2721, 2217, 2721, 2137, 3162, 3145, 3162, 2217, 2721, 2217, 2721, 3209, 378, 3209, 67, 2137, 3162, 3145, 442, 2137, 3162, 3145, 67, 3162, 3162, 1242, 67, 3162, 67, 67, 67]
private theorem r126_32 : insertionInterval 8 (reps8[126]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat126_32 (by decide +kernel)
private def dat126_64 : Array Nat := #[2137, 2385, 2217, 3242, 2137, 2385, 3145, 3162, 2217, 3162, 2217, 3242, 3209, 634, 3209, 67, 2137, 2385, 3145, 698, 2137, 2385, 3145, 67, 3162, 3162, 1242, 67, 3162, 67, 67, 67]
private theorem r126_64 : insertionInterval 8 (reps8[126]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat126_64 (by decide +kernel)
private def dat126_96 : Array Nat := #[2137, 826, 2217, 826, 2137, 826, 3145, 67, 2217, 826, 2217, 67, 3209, 67, 67, 67, 2137, 826, 3145, 67, 2137, 67, 67, 67, 3162, 67, 67, 67, 67, 67, 67, 67]
private theorem r126_96 : insertionInterval 8 (reps8[126]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat126_96 (by decide +kernel)
private def dat126_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r126_128 : insertionInterval 8 (reps8[126]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat126_128 (by decide +kernel)
private def dat126_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r126_160 : insertionInterval 8 (reps8[126]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat126_160 (by decide +kernel)
private def dat126_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r126_192 : insertionInterval 8 (reps8[126]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat126_192 (by decide +kernel)
private def dat126_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r126_224 : insertionInterval 8 (reps8[126]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat126_224 (by decide +kernel)
private theorem p126 : familyInterval 8 reps8 reps9 126 127 := singleton_family (join_interval (join_interval (join_interval r126_0 r126_32) (join_interval r126_64 r126_96)) (join_interval (join_interval r126_128 r126_160) (join_interval r126_192 r126_224)))
theorem residual_extension_8_126 : familyInterval 8 reps8 reps9 126 127 := p126
#print axioms residual_extension_8_126
end Erdos151.Order67.ResidualAtlas
