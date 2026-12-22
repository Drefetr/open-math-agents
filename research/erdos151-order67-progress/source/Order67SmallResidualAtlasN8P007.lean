import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat7_0 : Array Nat := #[2105, 2353, 2217, 3841, 2137, 2641, 2249, 3841, 2105, 2353, 2217, 3841, 3209, 2833, 3209, 3841, 2105, 2353, 3841, 3841, 2137, 2641, 3841, 3841, 2105, 2353, 3841, 3841, 2833, 2833, 3841, 67]
private theorem r7_0 : insertionInterval 8 (reps8[7]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat7_0 (by decide +kernel)
private def dat7_32 : Array Nat := #[2105, 2641, 2217, 2282, 2137, 2641, 2249, 3274, 2105, 378, 2217, 378, 3209, 378, 3209, 67, 2105, 2641, 250, 250, 2137, 2641, 250, 67, 2105, 378, 250, 67, 3242, 67, 67, 67]
private theorem r7_32 : insertionInterval 8 (reps8[7]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat7_32 (by decide +kernel)
private def dat7_64 : Array Nat := #[2105, 2353, 2217, 2282, 2137, 634, 2249, 634, 2105, 2353, 2217, 3242, 3209, 634, 3209, 67, 2105, 2353, 250, 250, 2137, 634, 250, 67, 2105, 2353, 250, 67, 3242, 67, 67, 67]
private theorem r7_64 : insertionInterval 8 (reps8[7]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat7_64 (by decide +kernel)
private def dat7_96 : Array Nat := #[2105, 2170, 2217, 2282, 2137, 634, 2249, 67, 2105, 378, 2217, 67, 3209, 67, 67, 67, 2105, 2170, 250, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r7_96 : insertionInterval 8 (reps8[7]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat7_96 (by decide +kernel)
private def dat7_128 : Array Nat := #[2105, 2353, 2217, 4397265789762338854281228, 2137, 2641, 2249, 4326465923055505878061236, 2105, 2353, 2217, 4364391852269627403964596, 2833, 2833, 3168, 67, 2105, 2353, 250, 250, 2137, 2641, 250, 67, 2105, 2353, 250, 67, 2833, 67, 67, 67]
private theorem r7_128 : insertionInterval 8 (reps8[7]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat7_128 (by decide +kernel)
private def dat7_160 : Array Nat := #[2105, 2641, 2217, 2170, 2137, 2641, 2249, 67, 2105, 378, 2217, 67, 3168, 67, 67, 67, 2105, 2641, 250, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r7_160 : insertionInterval 8 (reps8[7]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat7_160 (by decide +kernel)
private def dat7_192 : Array Nat := #[2105, 2353, 2217, 2170, 2137, 634, 2249, 67, 2105, 2353, 2217, 67, 3168, 67, 67, 67, 2105, 2353, 250, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r7_192 : insertionInterval 8 (reps8[7]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat7_192 (by decide +kernel)
private def dat7_224 : Array Nat := #[2105, 2170, 2217, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r7_224 : insertionInterval 8 (reps8[7]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat7_224 (by decide +kernel)
private theorem p7 : familyInterval 8 reps8 reps9 7 8 := singleton_family (join_interval (join_interval (join_interval r7_0 r7_32) (join_interval r7_64 r7_96)) (join_interval (join_interval r7_128 r7_160) (join_interval r7_192 r7_224)))
theorem residual_extension_8_7 : familyInterval 8 reps8 reps9 7 8 := p7
#print axioms residual_extension_8_7
end Erdos151.Order67.ResidualAtlas
