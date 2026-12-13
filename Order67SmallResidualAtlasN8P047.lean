import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat47_0 : Array Nat := #[2137, 2641, 2153, 3233, 2137, 2641, 250, 250, 2201, 3233, 2217, 3233, 2201, 4465758446925264579465324, 250, 250, 2137, 2641, 2153, 3901426426738728027426924, 2137, 2641, 250, 250, 2329, 2898, 2345, 3490, 2329, 2898, 250, 67]
private theorem r47_0 : insertionInterval 8 (reps8[47]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat47_0 (by decide +kernel)
private def dat47_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r47_32 : insertionInterval 8 (reps8[47]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat47_32 (by decide +kernel)
private def dat47_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r47_64 : insertionInterval 8 (reps8[47]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat47_64 (by decide +kernel)
private def dat47_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r47_96 : insertionInterval 8 (reps8[47]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat47_96 (by decide +kernel)
private def dat47_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r47_128 : insertionInterval 8 (reps8[47]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat47_128 (by decide +kernel)
private def dat47_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r47_160 : insertionInterval 8 (reps8[47]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat47_160 (by decide +kernel)
private def dat47_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r47_192 : insertionInterval 8 (reps8[47]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat47_192 (by decide +kernel)
private def dat47_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r47_224 : insertionInterval 8 (reps8[47]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat47_224 (by decide +kernel)
private theorem p47 : familyInterval 8 reps8 reps9 47 48 := singleton_family (join_interval (join_interval (join_interval r47_0 r47_32) (join_interval r47_64 r47_96)) (join_interval (join_interval r47_128 r47_160) (join_interval r47_192 r47_224)))
theorem residual_extension_8_47 : familyInterval 8 reps8 reps9 47 48 := p47
#print axioms residual_extension_8_47
end Erdos151.Order67.ResidualAtlas
