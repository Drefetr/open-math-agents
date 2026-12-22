import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat26_0 : Array Nat := #[2137, 2641, 2153, 3361, 2137, 2641, 250, 250, 2201, 2705, 2217, 3361, 2201, 2705, 250, 250, 2137, 2641, 2153, 3361, 2137, 2641, 250, 250, 2329, 3361, 2345, 3361, 2329, 4543381364237756759279716, 250, 67]
private theorem r26_0 : insertionInterval 8 (reps8[26]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat26_0 (by decide +kernel)
private def dat26_32 : Array Nat := #[2137, 2641, 2153, 4434523639535347750311980, 2137, 2641, 250, 250, 2201, 2705, 2217, 3490, 2201, 2705, 250, 67, 2137, 2641, 2153, 3426, 2137, 2641, 250, 67, 2496, 2496, 2496, 67, 2496, 67, 67, 67]
private theorem r26_32 : insertionInterval 8 (reps8[26]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat26_32 (by decide +kernel)
private def dat26_64 : Array Nat := #[2137, 3361, 2153, 3361, 2137, 730, 250, 250, 2201, 3361, 2217, 3361, 2201, 730, 250, 67, 2137, 3361, 2153, 3361, 2137, 730, 250, 67, 2329, 3361, 2345, 67, 2329, 67, 67, 67]
private theorem r26_64 : insertionInterval 8 (reps8[26]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat26_64 (by decide +kernel)
private def dat26_96 : Array Nat := #[2137, 730, 2153, 730, 2137, 730, 250, 67, 2201, 730, 2217, 67, 2201, 67, 67, 67, 2137, 730, 2153, 67, 2137, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r26_96 : insertionInterval 8 (reps8[26]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat26_96 (by decide +kernel)
private def dat26_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r26_128 : insertionInterval 8 (reps8[26]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat26_128 (by decide +kernel)
private def dat26_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r26_160 : insertionInterval 8 (reps8[26]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat26_160 (by decide +kernel)
private def dat26_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r26_192 : insertionInterval 8 (reps8[26]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat26_192 (by decide +kernel)
private def dat26_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r26_224 : insertionInterval 8 (reps8[26]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat26_224 (by decide +kernel)
private theorem p26 : familyInterval 8 reps8 reps9 26 27 := singleton_family (join_interval (join_interval (join_interval r26_0 r26_32) (join_interval r26_64 r26_96)) (join_interval (join_interval r26_128 r26_160) (join_interval r26_192 r26_224)))
theorem residual_extension_8_26 : familyInterval 8 reps8 reps9 26 27 := p26
#print axioms residual_extension_8_26
end Erdos151.Order67.ResidualAtlas
