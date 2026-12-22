import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat0_0 : Array Nat := #[2137, 2641, 2153, 3169, 2137, 2641, 3649, 3649, 2201, 2705, 2217, 3233, 2201, 2705, 3713, 3713, 2137, 2641, 2153, 3169, 2137, 2641, 3649, 3649, 2329, 2833, 2345, 3361, 2329, 2833, 3841, 67]
private theorem r0_0 : insertionInterval 8 (reps8[0]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat0_0 (by decide +kernel)
private def dat0_32 : Array Nat := #[2137, 2641, 2153, 3169, 2137, 2641, 3649, 3649, 2201, 2705, 2217, 3233, 2201, 2705, 3713, 67, 2137, 2641, 2153, 3169, 2137, 2641, 3649, 67, 2496, 2496, 2496, 67, 2496, 67, 67, 67]
private theorem r0_32 : insertionInterval 8 (reps8[0]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat0_32 (by decide +kernel)
private def dat0_64 : Array Nat := #[2137, 3169, 2153, 3169, 2137, 730, 250, 250, 2201, 3233, 2217, 3233, 2201, 730, 250, 67, 2137, 3169, 2153, 3169, 2137, 730, 250, 67, 2329, 3361, 2345, 67, 2329, 67, 67, 67]
private theorem r0_64 : insertionInterval 8 (reps8[0]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat0_64 (by decide +kernel)
private def dat0_96 : Array Nat := #[2137, 3169, 2153, 3169, 2137, 730, 250, 67, 2201, 3233, 2217, 67, 2201, 67, 67, 67, 2137, 3169, 2153, 67, 2137, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r0_96 : insertionInterval 8 (reps8[0]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat0_96 (by decide +kernel)
private def dat0_128 : Array Nat := #[2137, 2641, 2153, 1242, 2137, 2641, 250, 250, 2201, 2705, 2217, 1242, 2201, 2705, 250, 67, 2137, 2641, 2153, 1242, 2137, 2641, 250, 67, 2329, 2833, 2345, 67, 2329, 67, 67, 67]
private theorem r0_128 : insertionInterval 8 (reps8[0]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat0_128 (by decide +kernel)
private def dat0_160 : Array Nat := #[2137, 2641, 2153, 1242, 2137, 2641, 250, 67, 2201, 2705, 2217, 67, 2201, 67, 67, 67, 2137, 2641, 2153, 67, 2137, 67, 67, 67, 2496, 67, 67, 67, 67, 67, 67, 67]
private theorem r0_160 : insertionInterval 8 (reps8[0]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat0_160 (by decide +kernel)
private def dat0_192 : Array Nat := #[2137, 730, 2153, 730, 2137, 730, 250, 67, 2201, 730, 2217, 67, 2201, 67, 67, 67, 2137, 730, 2153, 67, 2137, 67, 67, 67, 2329, 67, 67, 67, 67, 67, 67, 67]
private theorem r0_192 : insertionInterval 8 (reps8[0]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat0_192 (by decide +kernel)
private def dat0_224 : Array Nat := #[2137, 730, 2153, 67, 2137, 67, 67, 67, 2201, 67, 67, 67, 67, 67, 67, 67, 2137, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r0_224 : insertionInterval 8 (reps8[0]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat0_224 (by decide +kernel)
private theorem p0 : familyInterval 8 reps8 reps9 0 1 := singleton_family (join_interval (join_interval (join_interval r0_0 r0_32) (join_interval r0_64 r0_96)) (join_interval (join_interval r0_128 r0_160) (join_interval r0_192 r0_224)))
theorem residual_extension_8_0 : familyInterval 8 reps8 reps9 0 1 := p0
#print axioms residual_extension_8_0
end Erdos151.Order67.ResidualAtlas
