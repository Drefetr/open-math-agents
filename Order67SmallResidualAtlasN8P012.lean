import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat12_0 : Array Nat := #[2105, 2609, 2217, 3457, 2137, 2641, 2377, 3457, 2105, 2609, 2217, 3457, 2441, 3457, 2441, 3457, 2105, 2609, 2377, 2674, 2137, 2641, 2377, 4317436419714808066738324, 2105, 2609, 250, 250, 4387579461036186612596844, 4401571478730331117848652, 250, 67]
private theorem r12_0 : insertionInterval 8 (reps8[12]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat12_0 (by decide +kernel)
private def dat12_32 : Array Nat := #[2105, 2609, 2217, 2674, 2137, 2641, 378, 378, 2105, 2609, 2217, 4357576498649673651849364, 4427571425727244678004844, 4439488184713096858699852, 378, 67, 2105, 2609, 2170, 2674, 2137, 2641, 378, 67, 2105, 2609, 250, 67, 490, 67, 67, 67]
private theorem r12_32 : insertionInterval 8 (reps8[12]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat12_32 (by decide +kernel)
private def dat12_64 : Array Nat := #[2105, 3457, 2217, 3457, 2137, 3457, 2377, 3457, 2105, 3457, 2217, 3457, 2441, 3457, 2441, 67, 2105, 634, 2377, 634, 2137, 634, 2377, 67, 2105, 634, 250, 67, 4467729539494028446826532, 67, 67, 67]
private theorem r12_64 : insertionInterval 8 (reps8[12]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat12_64 (by decide +kernel)
private def dat12_96 : Array Nat := #[2105, 634, 2217, 634, 2137, 634, 378, 67, 2105, 634, 2217, 67, 4470237684198511692251172, 67, 67, 67, 2105, 634, 2170, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r12_96 : insertionInterval 8 (reps8[12]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat12_96 (by decide +kernel)
private def dat12_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r12_128 : insertionInterval 8 (reps8[12]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat12_128 (by decide +kernel)
private def dat12_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r12_160 : insertionInterval 8 (reps8[12]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat12_160 (by decide +kernel)
private def dat12_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r12_192 : insertionInterval 8 (reps8[12]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat12_192 (by decide +kernel)
private def dat12_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r12_224 : insertionInterval 8 (reps8[12]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat12_224 (by decide +kernel)
private theorem p12 : familyInterval 8 reps8 reps9 12 13 := singleton_family (join_interval (join_interval (join_interval r12_0 r12_32) (join_interval r12_64 r12_96)) (join_interval (join_interval r12_128 r12_160) (join_interval r12_192 r12_224)))
theorem residual_extension_8_12 : familyInterval 8 reps8 reps9 12 13 := p12
#print axioms residual_extension_8_12
end Erdos151.Order67.ResidualAtlas
