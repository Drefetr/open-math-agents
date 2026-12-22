import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat60_0 : Array Nat := #[2105, 2609, 2249, 3617, 2201, 4321741842627625680900180, 2249, 3896731766119290723434548, 2105, 2609, 3617, 3617, 2201, 2738, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r60_0 : insertionInterval 8 (reps8[60]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat60_0 (by decide +kernel)
private def dat60_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r60_32 : insertionInterval 8 (reps8[60]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat60_32 (by decide +kernel)
private def dat60_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r60_64 : insertionInterval 8 (reps8[60]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat60_64 (by decide +kernel)
private def dat60_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r60_96 : insertionInterval 8 (reps8[60]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat60_96 (by decide +kernel)
private def dat60_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r60_128 : insertionInterval 8 (reps8[60]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat60_128 (by decide +kernel)
private def dat60_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r60_160 : insertionInterval 8 (reps8[60]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat60_160 (by decide +kernel)
private def dat60_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r60_192 : insertionInterval 8 (reps8[60]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat60_192 (by decide +kernel)
private def dat60_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r60_224 : insertionInterval 8 (reps8[60]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat60_224 (by decide +kernel)
private theorem p60 : familyInterval 8 reps8 reps9 60 61 := singleton_family (join_interval (join_interval (join_interval r60_0 r60_32) (join_interval r60_64 r60_96)) (join_interval (join_interval r60_128 r60_160) (join_interval r60_192 r60_224)))
theorem residual_extension_8_60 : familyInterval 8 reps8 reps9 60 61 := p60
#print axioms residual_extension_8_60
end Erdos151.Order67.ResidualAtlas
