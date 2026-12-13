import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat108_0 : Array Nat := #[1081, 1361, 1193, 14317706918844802215084, 1113, 1361, 14925774013601883456348, 14779888656876955015924, 1081, 14787963733058955778908, 1193, 14936719608975202552564, 634, 634, 634, 634, 1081, 1361, 1594, 1874, 1113, 1361, 1370, 1874, 1081, 474, 1594, 474, 250, 250, 250, 59]
private theorem r108_0 : insertionInterval 7 (reps7[108]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat108_0 (by decide +kernel)
private def dat108_32 : Array Nat := #[1081, 1210, 1193, 1706, 1113, 442, 442, 442, 1081, 1210, 1193, 1706, 378, 378, 378, 59, 1081, 1594, 1594, 1594, 1113, 442, 442, 59, 1081, 1210, 1594, 59, 250, 59, 59, 59]
private theorem r108_32 : insertionInterval 7 (reps7[108]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat108_32 (by decide +kernel)
private def dat108_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r108_64 : insertionInterval 7 (reps7[108]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat108_64 (by decide +kernel)
private def dat108_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r108_96 : insertionInterval 7 (reps7[108]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat108_96 (by decide +kernel)
private theorem p108 : familyInterval 7 reps7 reps8 108 109 := singleton_family (join_interval (join_interval r108_0 r108_32) (join_interval r108_64 r108_96))
theorem residual_extension_7_108 : familyInterval 7 reps7 reps8 108 109 := p108
#print axioms residual_extension_7_108
end Erdos151.Order67.ResidualAtlas
