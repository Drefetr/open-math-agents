import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat95_0 : Array Nat := #[2105, 2609, 2345, 4460894460090177044545764, 2137, 2641, 2377, 4326612960657591865245852, 2105, 2609, 2345, 4364391890268749260456092, 2201, 2705, 3209, 5107592868106032424452196, 2105, 2609, 2345, 4402177811718330609401900, 2137, 2641, 2377, 5109953947764676312498284, 2105, 2609, 2345, 5110101519465466206683244, 3337, 2272, 3337, 67]
private theorem r95_0 : insertionInterval 8 (reps8[95]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat95_0 (by decide +kernel)
private def dat95_32 : Array Nat := #[2105, 2609, 3209, 378, 2137, 2641, 3209, 378, 2105, 2609, 3209, 378, 2201, 2705, 3209, 67, 2105, 2609, 378, 378, 2137, 2641, 378, 67, 2105, 2609, 378, 67, 2272, 67, 67, 67]
private theorem r95_32 : insertionInterval 8 (reps8[95]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat95_32 (by decide +kernel)
private def dat95_64 : Array Nat := #[2105, 634, 2345, 634, 2137, 634, 2377, 634, 2105, 634, 2345, 634, 2201, 634, 3209, 67, 2105, 634, 2345, 634, 2137, 634, 2377, 67, 2105, 634, 2345, 67, 3337, 67, 67, 67]
private theorem r95_64 : insertionInterval 8 (reps8[95]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat95_64 (by decide +kernel)
private def dat95_96 : Array Nat := #[2105, 634, 3209, 378, 2137, 634, 3209, 67, 2105, 634, 3209, 67, 2201, 67, 67, 67, 2105, 634, 378, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r95_96 : insertionInterval 8 (reps8[95]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat95_96 (by decide +kernel)
private def dat95_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r95_128 : insertionInterval 8 (reps8[95]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat95_128 (by decide +kernel)
private def dat95_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r95_160 : insertionInterval 8 (reps8[95]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat95_160 (by decide +kernel)
private def dat95_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r95_192 : insertionInterval 8 (reps8[95]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat95_192 (by decide +kernel)
private def dat95_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r95_224 : insertionInterval 8 (reps8[95]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat95_224 (by decide +kernel)
private theorem p95 : familyInterval 8 reps8 reps9 95 96 := singleton_family (join_interval (join_interval (join_interval r95_0 r95_32) (join_interval r95_64 r95_96)) (join_interval (join_interval r95_128 r95_160) (join_interval r95_192 r95_224)))
theorem residual_extension_8_95 : familyInterval 8 reps8 reps9 95 96 := p95
#print axioms residual_extension_8_95
end Erdos151.Order67.ResidualAtlas
