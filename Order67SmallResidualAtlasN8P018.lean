import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat18_0 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 3649, 3649, 2201, 3361, 2217, 3361, 2201, 730, 442, 250, 2329, 2641, 2345, 3169, 2329, 2641, 3649, 3649, 2329, 3361, 2345, 3361, 2329, 730, 442, 67]
private theorem r18_0 : insertionInterval 8 (reps8[18]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat18_0 (by decide +kernel)
private def dat18_32 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 3649, 3649, 2201, 474, 2217, 474, 2201, 474, 442, 67, 2585, 2641, 3169, 3169, 2585, 2641, 3649, 67, 2585, 474, 3193363933574295607443660, 67, 2585, 67, 67, 67]
private theorem r18_32 : insertionInterval 8 (reps8[18]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat18_32 (by decide +kernel)
private def dat18_64 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 442, 2201, 3361, 2217, 3361, 2201, 730, 442, 67, 2329, 3169, 2345, 3169, 2329, 3797817009912754577350860, 442, 67, 2329, 3361, 2345, 67, 2329, 67, 67, 67]
private theorem r18_64 : insertionInterval 8 (reps8[18]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat18_64 (by decide +kernel)
private def dat18_96 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 67, 2201, 474, 2217, 67, 2201, 67, 67, 67, 3169, 3169, 3169, 67, 2944, 67, 67, 67, 2944, 67, 67, 67, 67, 67, 67, 67]
private theorem r18_96 : insertionInterval 8 (reps8[18]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat18_96 (by decide +kernel)
private def dat18_128 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 442, 2201, 730, 2217, 730, 2201, 730, 442, 67, 2329, 2641, 2345, 1434, 2329, 2641, 442, 67, 2329, 730, 2345, 67, 2329, 67, 67, 67]
private theorem r18_128 : insertionInterval 8 (reps8[18]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat18_128 (by decide +kernel)
private def dat18_160 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 67, 2201, 474, 2217, 67, 2201, 67, 67, 67, 2585, 2641, 2714, 67, 2585, 67, 67, 67, 2585, 67, 67, 67, 67, 67, 67, 67]
private theorem r18_160 : insertionInterval 8 (reps8[18]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat18_160 (by decide +kernel)
private def dat18_192 : Array Nat := #[2201, 2257, 2217, 2273, 2201, 2257, 442, 67, 2201, 730, 2217, 67, 2201, 67, 67, 67, 2329, 2458, 2345, 67, 2329, 67, 67, 67, 2329, 67, 67, 67, 67, 67, 67, 67]
private theorem r18_192 : insertionInterval 8 (reps8[18]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat18_192 (by decide +kernel)
private def dat18_224 : Array Nat := #[2201, 2257, 2217, 67, 2201, 67, 67, 67, 2201, 67, 67, 67, 67, 67, 67, 67, 2944, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r18_224 : insertionInterval 8 (reps8[18]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat18_224 (by decide +kernel)
private theorem p18 : familyInterval 8 reps8 reps9 18 19 := singleton_family (join_interval (join_interval (join_interval r18_0 r18_32) (join_interval r18_64 r18_96)) (join_interval (join_interval r18_128 r18_160) (join_interval r18_192 r18_224)))
theorem residual_extension_8_18 : familyInterval 8 reps8 reps9 18 19 := p18
#print axioms residual_extension_8_18
end Erdos151.Order67.ResidualAtlas
