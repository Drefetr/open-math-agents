import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat65_0 : Array Nat := #[1081, 1986, 1642, 1986, 1370, 1986, 1482, 1986, 1081, 7141921081565807423596, 1210, 1986, 1210, 1986, 1210, 1986, 1081, 9503068294204114382956, 1146, 1986, 1146, 1986, 1146, 1986, 1081, 9945693413641621609108, 1232, 1232, 1248, 1248, 1232, 59]
private theorem r65_0 : insertionInterval 7 (reps7[65]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat65_0 (by decide +kernel)
private def dat65_32 : Array Nat := #[1081, 1146, 1642, 1642, 378, 378, 378, 378, 1081, 1210, 1210, 1210, 378, 378, 378, 59, 1081, 1146, 1146, 1146, 378, 378, 378, 59, 1081, 1146, 1232, 59, 1248, 59, 59, 59]
private theorem r65_32 : insertionInterval 7 (reps7[65]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat65_32 (by decide +kernel)
private def dat65_64 : Array Nat := #[1081, 1146, 634, 634, 1370, 1370, 634, 634, 1081, 1210, 634, 634, 1210, 1210, 634, 59, 1081, 1146, 634, 634, 1146, 1146, 634, 59, 1081, 1146, 1232, 59, 1248, 59, 59, 59]
private theorem r65_64 : insertionInterval 7 (reps7[65]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat65_64 (by decide +kernel)
private def dat65_96 : Array Nat := #[1081, 1800, 634, 1800, 378, 1800, 378, 59, 1081, 1800, 634, 59, 378, 59, 59, 59, 1081, 1800, 634, 59, 378, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r65_96 : insertionInterval 7 (reps7[65]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat65_96 (by decide +kernel)
private theorem p65 : familyInterval 7 reps7 reps8 65 66 := singleton_family (join_interval (join_interval r65_0 r65_32) (join_interval r65_64 r65_96))
theorem residual_extension_7_65 : familyInterval 7 reps7 reps8 65 66 := p65
#print axioms residual_extension_7_65
end Erdos151.Order67.ResidualAtlas
