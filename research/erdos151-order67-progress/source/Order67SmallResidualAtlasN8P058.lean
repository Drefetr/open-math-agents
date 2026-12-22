import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat58_0 : Array Nat := #[2201, 2641, 2345, 3169, 2201, 2641, 2441, 3649, 2201, 2458, 2345, 2474, 2201, 2458, 2441, 442, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_0 : insertionInterval 8 (reps8[58]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat58_0 (by decide +kernel)
private def dat58_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_32 : insertionInterval 8 (reps8[58]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat58_32 (by decide +kernel)
private def dat58_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_64 : insertionInterval 8 (reps8[58]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat58_64 (by decide +kernel)
private def dat58_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_96 : insertionInterval 8 (reps8[58]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat58_96 (by decide +kernel)
private def dat58_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_128 : insertionInterval 8 (reps8[58]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat58_128 (by decide +kernel)
private def dat58_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_160 : insertionInterval 8 (reps8[58]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat58_160 (by decide +kernel)
private def dat58_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_192 : insertionInterval 8 (reps8[58]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat58_192 (by decide +kernel)
private def dat58_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_224 : insertionInterval 8 (reps8[58]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat58_224 (by decide +kernel)
private theorem p58 : familyInterval 8 reps8 reps9 58 59 := singleton_family (join_interval (join_interval (join_interval r58_0 r58_32) (join_interval r58_64 r58_96)) (join_interval (join_interval r58_128 r58_160) (join_interval r58_192 r58_224)))
theorem residual_extension_8_58 : familyInterval 8 reps8 reps9 58 59 := p58
#print axioms residual_extension_8_58
end Erdos151.Order67.ResidualAtlas
