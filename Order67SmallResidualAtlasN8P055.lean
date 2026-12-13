import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat55_0 : Array Nat := #[2105, 2833, 2153, 3169, 2201, 2833, 2249, 3903372593985828308975692, 2105, 2833, 250, 250, 2201, 2833, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r55_0 : insertionInterval 8 (reps8[55]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat55_0 (by decide +kernel)
private def dat55_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r55_32 : insertionInterval 8 (reps8[55]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat55_32 (by decide +kernel)
private def dat55_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r55_64 : insertionInterval 8 (reps8[55]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat55_64 (by decide +kernel)
private def dat55_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r55_96 : insertionInterval 8 (reps8[55]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat55_96 (by decide +kernel)
private def dat55_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r55_128 : insertionInterval 8 (reps8[55]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat55_128 (by decide +kernel)
private def dat55_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r55_160 : insertionInterval 8 (reps8[55]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat55_160 (by decide +kernel)
private def dat55_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r55_192 : insertionInterval 8 (reps8[55]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat55_192 (by decide +kernel)
private def dat55_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r55_224 : insertionInterval 8 (reps8[55]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat55_224 (by decide +kernel)
private theorem p55 : familyInterval 8 reps8 reps9 55 56 := singleton_family (join_interval (join_interval (join_interval r55_0 r55_32) (join_interval r55_64 r55_96)) (join_interval (join_interval r55_128 r55_160) (join_interval r55_192 r55_224)))
theorem residual_extension_8_55 : familyInterval 8 reps8 reps9 55 56 := p55
#print axioms residual_extension_8_55
end Erdos151.Order67.ResidualAtlas
