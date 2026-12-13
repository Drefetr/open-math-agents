import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat105_0 : Array Nat := #[2105, 3345, 2601, 2657, 2201, 3345, 4321741878515685211570396, 4470056639484695549608108, 2105, 3345, 2601, 250, 2201, 3345, 2458, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r105_0 : insertionInterval 8 (reps8[105]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat105_0 (by decide +kernel)
private def dat105_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r105_32 : insertionInterval 8 (reps8[105]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat105_32 (by decide +kernel)
private def dat105_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r105_64 : insertionInterval 8 (reps8[105]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat105_64 (by decide +kernel)
private def dat105_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r105_96 : insertionInterval 8 (reps8[105]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat105_96 (by decide +kernel)
private def dat105_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r105_128 : insertionInterval 8 (reps8[105]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat105_128 (by decide +kernel)
private def dat105_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r105_160 : insertionInterval 8 (reps8[105]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat105_160 (by decide +kernel)
private def dat105_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r105_192 : insertionInterval 8 (reps8[105]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat105_192 (by decide +kernel)
private def dat105_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r105_224 : insertionInterval 8 (reps8[105]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat105_224 (by decide +kernel)
private theorem p105 : familyInterval 8 reps8 reps9 105 106 := singleton_family (join_interval (join_interval (join_interval r105_0 r105_32) (join_interval r105_64 r105_96)) (join_interval (join_interval r105_128 r105_160) (join_interval r105_192 r105_224)))
theorem residual_extension_8_105 : familyInterval 8 reps8 reps9 105 106 := p105
#print axioms residual_extension_8_105
end Erdos151.Order67.ResidualAtlas
