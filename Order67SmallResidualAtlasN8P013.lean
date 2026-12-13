import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat13_0 : Array Nat := #[2105, 2609, 2345, 2914, 2201, 2770, 2249, 3522, 2105, 2609, 2345, 3634, 2201, 3634, 2506, 3634, 2105, 2609, 2345, 2914, 2377, 250, 2377, 250, 2105, 2609, 2345, 3634, 250, 250, 250, 67]
private theorem r13_0 : insertionInterval 8 (reps8[13]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat13_0 (by decide +kernel)
private def dat13_32 : Array Nat := #[2105, 2609, 2249, 378, 2201, 2770, 2249, 378, 2105, 2609, 378, 378, 2201, 3634, 378, 67, 2105, 2609, 378, 378, 250, 250, 250, 67, 2105, 2609, 378, 67, 250, 67, 67, 67]
private theorem r13_32 : insertionInterval 8 (reps8[13]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat13_32 (by decide +kernel)
private def dat13_64 : Array Nat := #[2105, 634, 2345, 634, 2201, 634, 2249, 634, 2105, 634, 2345, 634, 2201, 634, 2506, 67, 2105, 634, 2345, 634, 2377, 250, 2377, 67, 2105, 634, 2345, 67, 250, 67, 67, 67]
private theorem r13_64 : insertionInterval 8 (reps8[13]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat13_64 (by decide +kernel)
private def dat13_96 : Array Nat := #[2105, 634, 2249, 378, 2201, 634, 2249, 67, 2105, 634, 378, 67, 2201, 67, 67, 67, 2105, 2944, 2944, 67, 2944, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r13_96 : insertionInterval 8 (reps8[13]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat13_96 (by decide +kernel)
private def dat13_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r13_128 : insertionInterval 8 (reps8[13]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat13_128 (by decide +kernel)
private def dat13_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r13_160 : insertionInterval 8 (reps8[13]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat13_160 (by decide +kernel)
private def dat13_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r13_192 : insertionInterval 8 (reps8[13]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat13_192 (by decide +kernel)
private def dat13_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r13_224 : insertionInterval 8 (reps8[13]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat13_224 (by decide +kernel)
private theorem p13 : familyInterval 8 reps8 reps9 13 14 := singleton_family (join_interval (join_interval (join_interval r13_0 r13_32) (join_interval r13_64 r13_96)) (join_interval (join_interval r13_128 r13_160) (join_interval r13_192 r13_224)))
theorem residual_extension_8_13 : familyInterval 8 reps8 reps9 13 14 := p13
#print axioms residual_extension_8_13
end Erdos151.Order67.ResidualAtlas
