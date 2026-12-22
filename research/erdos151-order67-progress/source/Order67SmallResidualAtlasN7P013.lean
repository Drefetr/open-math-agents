import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat13_0 : Array Nat := #[1081, 1329, 1193, 3292857428261307916932, 1113, 1361, 1225, 14527576599367215352580, 1081, 1329, 1193, 14675150543160845929220, 1673, 17442738739180029903284, 1673, 16733010140679087260516, 1081, 1329, 250, 250, 1113, 1361, 250, 250, 1081, 1329, 250, 250, 10359263322068914044996, 17175731444294926994300, 250, 59]
private theorem r13_0 : insertionInterval 7 (reps7[13]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat13_0 (by decide +kernel)
private def dat13_32 : Array Nat := #[1081, 378, 1193, 378, 1113, 378, 1225, 378, 1081, 378, 1193, 378, 1673, 378, 1673, 59, 1081, 378, 250, 250, 1113, 378, 250, 59, 1081, 378, 250, 59, 1706, 59, 59, 59]
private theorem r13_32 : insertionInterval 7 (reps7[13]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat13_32 (by decide +kernel)
private def dat13_64 : Array Nat := #[1081, 1329, 1193, 1394, 1113, 1361, 1225, 1394, 1081, 1329, 1193, 1394, 1632, 1632, 1632, 59, 1081, 1329, 250, 250, 1113, 1361, 250, 59, 1081, 1329, 250, 59, 1632, 59, 59, 59]
private theorem r13_64 : insertionInterval 7 (reps7[13]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat13_64 (by decide +kernel)
private def dat13_96 : Array Nat := #[1081, 378, 1193, 378, 1113, 378, 1225, 59, 1081, 378, 1193, 59, 1632, 59, 59, 59, 1081, 378, 250, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r13_96 : insertionInterval 7 (reps7[13]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat13_96 (by decide +kernel)
private theorem p13 : familyInterval 7 reps7 reps8 13 14 := singleton_family (join_interval (join_interval r13_0 r13_32) (join_interval r13_64 r13_96))
theorem residual_extension_7_13 : familyInterval 7 reps7 reps8 13 14 := p13
#print axioms residual_extension_7_13
end Erdos151.Order67.ResidualAtlas
