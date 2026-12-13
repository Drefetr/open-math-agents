import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat149_0 : Array Nat := #[1081, 1329, 1193, 1441, 1113, 1361, 1225, 1473, 1081, 1329, 1193, 1441, 1561, 15229084985565099594348, 15229123116632377459308, 17442738739180029903340, 1081, 1329, 250, 250, 1113, 1361, 250, 250, 1081, 1329, 250, 250, 1561, 17452432605434795788916, 250, 59]
private theorem r149_0 : insertionInterval 7 (reps7[149]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat149_0 (by decide +kernel)
private def dat149_32 : Array Nat := #[1081, 378, 1193, 378, 1113, 378, 1225, 378, 1081, 378, 1193, 378, 1561, 378, 17461653857619272041076, 59, 1081, 378, 250, 250, 1113, 378, 250, 59, 1081, 378, 250, 59, 1561, 59, 59, 59]
private theorem r149_32 : insertionInterval 7 (reps7[149]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat149_32 (by decide +kernel)
private def dat149_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r149_64 : insertionInterval 7 (reps7[149]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat149_64 (by decide +kernel)
private def dat149_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r149_96 : insertionInterval 7 (reps7[149]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat149_96 (by decide +kernel)
private theorem p149 : familyInterval 7 reps7 reps8 149 150 := singleton_family (join_interval (join_interval r149_0 r149_32) (join_interval r149_64 r149_96))
theorem residual_extension_7_149 : familyInterval 7 reps7 reps8 149 150 := p149
#print axioms residual_extension_7_149
end Erdos151.Order67.ResidualAtlas
