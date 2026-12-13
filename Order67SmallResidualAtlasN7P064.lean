import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat64_0 : Array Nat := #[1081, 1361, 1193, 1697, 1113, 1361, 4928313903782947391652, 4873595697138696398892, 1081, 1697, 1193, 1697, 1370, 14675718550867622760500, 1706, 16983326717012632835044, 1081, 1361, 1370, 12461568697997574934580, 1113, 1361, 1370, 17140664324093836301284, 1081, 14805493995160390340924, 474, 474, 1370, 746, 250, 59]
private theorem r64_0 : insertionInterval 7 (reps7[64]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat64_0 (by decide +kernel)
private def dat64_32 : Array Nat := #[1081, 1697, 1193, 1697, 1113, 1706, 1706, 1706, 1081, 1697, 1193, 1697, 378, 378, 378, 59, 1081, 12451811498840512012900, 1706, 1706, 1113, 12879358620017370862484, 442, 59, 1081, 1706, 474, 59, 378, 59, 59, 59]
private theorem r64_32 : insertionInterval 7 (reps7[64]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat64_32 (by decide +kernel)
private def dat64_64 : Array Nat := #[1081, 1361, 1193, 1370, 1113, 1361, 1370, 1370, 1081, 14656199535571142484580, 1193, 15230706149495729656724, 1370, 1370, 634, 59, 1081, 1361, 698, 698, 1113, 1361, 698, 59, 1081, 1370, 698, 59, 1370, 59, 59, 59]
private theorem r64_64 : insertionInterval 7 (reps7[64]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat64_64 (by decide +kernel)
private def dat64_96 : Array Nat := #[1081, 1800, 1193, 1800, 1113, 1800, 1370, 59, 1081, 1800, 1193, 59, 378, 59, 59, 59, 1081, 1800, 698, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r64_96 : insertionInterval 7 (reps7[64]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat64_96 (by decide +kernel)
private theorem p64 : familyInterval 7 reps7 reps8 64 65 := singleton_family (join_interval (join_interval r64_0 r64_32) (join_interval r64_64 r64_96))
theorem residual_extension_7_64 : familyInterval 7 reps7 reps8 64 65 := p64
#print axioms residual_extension_7_64
end Erdos151.Order67.ResidualAtlas
