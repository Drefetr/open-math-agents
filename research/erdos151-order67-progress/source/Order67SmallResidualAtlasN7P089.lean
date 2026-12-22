import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat89_0 : Array Nat := #[1081, 1329, 1225, 14178708242151797076724, 1225, 5610235589328201362292, 1225, 5619932227457401920164, 1081, 1329, 378, 378, 1338, 1842, 378, 378, 1081, 1329, 1338, 1842, 1338, 1842, 698, 698, 1081, 1329, 378, 378, 1338, 1842, 250, 59]
private theorem r89_0 : insertionInterval 7 (reps7[89]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat89_0 (by decide +kernel)
private def dat89_32 : Array Nat := #[1081, 1594, 1225, 1738, 1225, 1738, 1225, 1738, 1081, 1594, 378, 378, 1594, 1594, 378, 59, 1081, 1594, 1338, 1594, 1338, 1594, 442, 59, 1081, 1594, 378, 59, 1338, 59, 59, 59]
private theorem r89_32 : insertionInterval 7 (reps7[89]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat89_32 (by decide +kernel)
private def dat89_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r89_64 : insertionInterval 7 (reps7[89]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat89_64 (by decide +kernel)
private def dat89_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r89_96 : insertionInterval 7 (reps7[89]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat89_96 (by decide +kernel)
private theorem p89 : familyInterval 7 reps7 reps8 89 90 := singleton_family (join_interval (join_interval r89_0 r89_32) (join_interval r89_64 r89_96))
theorem residual_extension_7_89 : familyInterval 7 reps7 reps8 89 90 := p89
#print axioms residual_extension_7_89
end Erdos151.Order67.ResidualAtlas
