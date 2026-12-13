import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat154_0 : Array Nat := #[1193, 1361, 1193, 1258, 1361, 1361, 5620066806581415283492, 1874, 1193, 7971484132959799257892, 1193, 1706, 1706, 1874, 1706, 1706, 1361, 1361, 1258, 250, 1361, 1361, 498, 250, 1706, 1394, 1706, 250, 1706, 1874, 1706, 59]
private theorem r154_0 : insertionInterval 7 (reps7[154]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat154_0 (by decide +kernel)
private def dat154_32 : Array Nat := #[1193, 490, 1193, 378, 1258, 490, 1258, 378, 1193, 490, 1193, 378, 1706, 490, 1706, 59, 12453356003165031958908, 490, 1258, 250, 1874, 490, 1258, 59, 1706, 490, 1706, 59, 1706, 59, 59, 59]
private theorem r154_32 : insertionInterval 7 (reps7[154]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat154_32 (by decide +kernel)
private def dat154_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r154_64 : insertionInterval 7 (reps7[154]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat154_64 (by decide +kernel)
private def dat154_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r154_96 : insertionInterval 7 (reps7[154]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat154_96 (by decide +kernel)
private theorem p154 : familyInterval 7 reps7 reps8 154 155 := singleton_family (join_interval (join_interval r154_0 r154_32) (join_interval r154_64 r154_96))
theorem residual_extension_7_154 : familyInterval 7 reps7 reps8 154 155 := p154
#print axioms residual_extension_7_154
end Erdos151.Order67.ResidualAtlas
