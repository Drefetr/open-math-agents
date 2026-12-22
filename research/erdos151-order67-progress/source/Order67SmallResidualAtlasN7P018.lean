import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat18_0 : Array Nat := #[1081, 1329, 1193, 14317706918844802214892, 1113, 1361, 1225, 14471734777635795018868, 1081, 1329, 1193, 14619308721429425595508, 14631296783023296023548, 14233474215392405107556, 14381050270250327278436, 17423063110537792627324, 1081, 1329, 250, 250, 1113, 1361, 250, 250, 1081, 1329, 250, 250, 14823771573866167011540, 15237123910900206543148, 250, 59]
private theorem r18_0 : insertionInterval 7 (reps7[18]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat18_0 (by decide +kernel)
private def dat18_32 : Array Nat := #[1081, 378, 1193, 378, 1113, 378, 1225, 378, 1081, 378, 1193, 378, 14971343406605478166740, 378, 15246923594163836551468, 59, 1081, 378, 250, 250, 1113, 378, 250, 59, 1081, 378, 250, 59, 15248652554208684310668, 59, 59, 59]
private theorem r18_32 : insertionInterval 7 (reps7[18]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat18_32 (by decide +kernel)
private def dat18_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r18_64 : insertionInterval 7 (reps7[18]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat18_64 (by decide +kernel)
private def dat18_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r18_96 : insertionInterval 7 (reps7[18]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat18_96 (by decide +kernel)
private theorem p18 : familyInterval 7 reps7 reps8 18 19 := singleton_family (join_interval (join_interval r18_0 r18_32) (join_interval r18_64 r18_96))
theorem residual_extension_7_18 : familyInterval 7 reps7 reps8 18 19 := p18
#print axioms residual_extension_7_18
end Erdos151.Order67.ResidualAtlas
