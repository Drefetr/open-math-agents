import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat4_0 : Array Nat := #[2105, 2609, 2345, 3393, 2137, 2705, 2377, 3393, 2105, 2609, 2345, 3713, 2201, 2705, 3713, 3713, 2105, 2609, 2345, 3393, 2137, 3393, 2377, 3393, 2105, 2609, 2345, 2551169177319661142870212, 2272, 2272, 2272, 67]
private theorem r4_0 : insertionInterval 8 (reps8[4]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat4_0 (by decide +kernel)
private def dat4_32 : Array Nat := #[2105, 2609, 3713, 3713, 2137, 2705, 3713, 3713, 2105, 2609, 3713, 3713, 2201, 2705, 3713, 67, 2105, 2609, 378, 378, 2137, 3108565766660153260118140, 378, 67, 2105, 2609, 378, 67, 2272, 67, 67, 67]
private theorem r4_32 : insertionInterval 8 (reps8[4]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat4_32 (by decide +kernel)
private def dat4_64 : Array Nat := #[2105, 3393, 2345, 3393, 2137, 3393, 2377, 3393, 2105, 634, 2345, 634, 2201, 634, 3710666954905300497924220, 67, 2105, 3393, 2345, 3393, 2137, 3393, 2377, 67, 2105, 634, 2345, 67, 2272, 67, 67, 67]
private theorem r4_64 : insertionInterval 8 (reps8[4]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat4_64 (by decide +kernel)
private def dat4_96 : Array Nat := #[2105, 2170, 378, 378, 2137, 698, 378, 67, 2105, 634, 378, 67, 2201, 67, 67, 67, 2105, 2170, 378, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r4_96 : insertionInterval 8 (reps8[4]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat4_96 (by decide +kernel)
private def dat4_128 : Array Nat := #[2105, 2609, 2345, 2170, 2137, 2705, 2377, 1146, 2105, 2609, 2345, 2234, 2201, 2705, 2234, 67, 2105, 2609, 2345, 2170, 2137, 2170, 2377, 67, 2105, 2609, 2345, 67, 2272, 67, 67, 67]
private theorem r4_128 : insertionInterval 8 (reps8[4]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat4_128 (by decide +kernel)
private def dat4_160 : Array Nat := #[2105, 2609, 378, 378, 2137, 2705, 378, 67, 2105, 2609, 378, 67, 2201, 67, 67, 67, 2105, 2609, 378, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r4_160 : insertionInterval 8 (reps8[4]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat4_160 (by decide +kernel)
private def dat4_192 : Array Nat := #[2105, 2170, 2345, 2170, 2137, 2170, 2377, 67, 2105, 634, 2345, 67, 2201, 67, 67, 67, 2105, 2170, 2345, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r4_192 : insertionInterval 8 (reps8[4]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat4_192 (by decide +kernel)
private def dat4_224 : Array Nat := #[2105, 2170, 378, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r4_224 : insertionInterval 8 (reps8[4]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat4_224 (by decide +kernel)
private theorem p4 : familyInterval 8 reps8 reps9 4 5 := singleton_family (join_interval (join_interval (join_interval r4_0 r4_32) (join_interval r4_64 r4_96)) (join_interval (join_interval r4_128 r4_160) (join_interval r4_192 r4_224)))
theorem residual_extension_8_4 : familyInterval 8 reps8 reps9 4 5 := p4
#print axioms residual_extension_8_4
end Erdos151.Order67.ResidualAtlas
