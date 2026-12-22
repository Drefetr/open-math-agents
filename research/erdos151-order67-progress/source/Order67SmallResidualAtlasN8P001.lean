import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat1_0 : Array Nat := #[2105, 2353, 2217, 3649, 2137, 3649, 3649, 3649, 2105, 2353, 2217, 3713, 3713, 3713, 3713, 3713, 2105, 2353, 3649, 3649, 2137, 3649, 3649, 3649, 2105, 2353, 3841, 3841, 3841, 3841, 3841, 67]
private theorem r1_0 : insertionInterval 8 (reps8[1]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat1_0 (by decide +kernel)
private def dat1_32 : Array Nat := #[2105, 3649, 2217, 3649, 2137, 3649, 3649, 3649, 2105, 3713, 2217, 3713, 3713, 3713, 3713, 67, 2105, 3649, 3649, 3649, 2137, 3649, 3649, 67, 2105, 2496, 2496, 67, 2496, 67, 67, 67]
private theorem r1_32 : insertionInterval 8 (reps8[1]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat1_32 (by decide +kernel)
private def dat1_64 : Array Nat := #[2105, 2353, 2217, 3778, 2137, 3778, 3778, 3778, 2105, 2353, 2217, 3970, 3778, 746, 882, 67, 2105, 2353, 3778, 730, 2137, 3906, 946, 67, 2105, 2353, 3906, 67, 3906, 67, 67, 67]
private theorem r1_64 : insertionInterval 8 (reps8[1]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat1_64 (by decide +kernel)
private def dat1_96 : Array Nat := #[2105, 3778, 2217, 858, 2137, 938, 3778, 67, 2105, 3778, 2217, 67, 3778, 67, 67, 67, 2105, 3778, 3778, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_96 : insertionInterval 8 (reps8[1]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat1_96 (by decide +kernel)
private def dat1_128 : Array Nat := #[2105, 2353, 2217, 3778, 2137, 3778, 3778, 3778, 2105, 2353, 2217, 3970, 3778, 1258, 1394, 67, 2105, 2353, 3778, 1242, 2137, 3906, 1458, 67, 2105, 2353, 3906, 67, 3906, 67, 67, 67]
private theorem r1_128 : insertionInterval 8 (reps8[1]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat1_128 (by decide +kernel)
private def dat1_160 : Array Nat := #[2105, 3778, 2217, 1370, 2137, 1450, 3778, 67, 2105, 3778, 2217, 67, 3778, 67, 67, 67, 2105, 3778, 3778, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_160 : insertionInterval 8 (reps8[1]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat1_160 (by decide +kernel)
private def dat1_192 : Array Nat := #[2105, 2353, 2217, 1626, 2137, 1706, 1842, 67, 2105, 2353, 2217, 67, 1762, 67, 67, 67, 2105, 2353, 1746, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_192 : insertionInterval 8 (reps8[1]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat1_192 (by decide +kernel)
private def dat1_224 : Array Nat := #[2105, 1738, 2217, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_224 : insertionInterval 8 (reps8[1]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat1_224 (by decide +kernel)
private theorem p1 : familyInterval 8 reps8 reps9 1 2 := singleton_family (join_interval (join_interval (join_interval r1_0 r1_32) (join_interval r1_64 r1_96)) (join_interval (join_interval r1_128 r1_160) (join_interval r1_192 r1_224)))
theorem residual_extension_8_1 : familyInterval 8 reps8 reps9 1 2 := p1
#print axioms residual_extension_8_1
end Erdos151.Order67.ResidualAtlas
