import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat34_0 : Array Nat := #[1081, 1617, 1193, 14916757666960161538196, 1113, 1617, 1225, 12895573821713717198908, 1081, 14658496371381369868452, 1193, 15230714857627956379684, 250, 250, 250, 250, 1081, 1617, 1321, 10397665657932770542756, 1113, 1617, 10351557944035966026636, 17176875772020921008868, 1081, 10239924836850838541324, 1321, 17175830796167759332156, 250, 250, 250, 59]
private theorem r34_0 : insertionInterval 7 (reps7[34]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat34_0 (by decide +kernel)
private def dat34_32 : Array Nat := #[1081, 1617, 1193, 12756649031693008765540, 1113, 1617, 1225, 17322792399951617917724, 1081, 12455700076193534446428, 1193, 17323368719966456578852, 250, 250, 250, 59, 1081, 1617, 1424, 1424, 1113, 1617, 1424, 59, 1081, 12464346987993481874492, 1424, 59, 250, 59, 59, 59]
private theorem r34_32 : insertionInterval 7 (reps7[34]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat34_32 (by decide +kernel)
private def dat34_64 : Array Nat := #[1081, 1210, 1193, 1450, 1113, 1210, 1225, 826, 1081, 1210, 1193, 1450, 250, 250, 250, 59, 1081, 1210, 1321, 1338, 1113, 698, 1338, 59, 1081, 1210, 1321, 59, 250, 59, 59, 59]
private theorem r34_64 : insertionInterval 7 (reps7[34]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat34_64 (by decide +kernel)
private def dat34_96 : Array Nat := #[1081, 1210, 1193, 1210, 1113, 1210, 1225, 59, 1081, 1210, 1193, 59, 250, 59, 59, 59, 1081, 1210, 1424, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r34_96 : insertionInterval 7 (reps7[34]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat34_96 (by decide +kernel)
private theorem p34 : familyInterval 7 reps7 reps8 34 35 := singleton_family (join_interval (join_interval r34_0 r34_32) (join_interval r34_64 r34_96))
theorem residual_extension_7_34 : familyInterval 7 reps7 reps8 34 35 := p34
#print axioms residual_extension_7_34
end Erdos151.Order67.ResidualAtlas
