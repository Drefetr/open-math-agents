import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat80_0 : Array Nat := #[1081, 1361, 1193, 1697, 1113, 1361, 14924144272936847147828, 14971951392555432706756, 1081, 1697, 1193, 1697, 1370, 14935201886555199245228, 1706, 17323368719966456578228, 1081, 1361, 1370, 12730237265958796331948, 1113, 1361, 1370, 17462261843569226580148, 1081, 14805493995160390341140, 1370, 12316806821196725291244, 1370, 14824953768772637821164, 250, 59]
private theorem r80_0 : insertionInterval 7 (reps7[80]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat80_0 (by decide +kernel)
private def dat80_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r80_32 : insertionInterval 7 (reps7[80]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat80_32 (by decide +kernel)
private def dat80_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r80_64 : insertionInterval 7 (reps7[80]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat80_64 (by decide +kernel)
private def dat80_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r80_96 : insertionInterval 7 (reps7[80]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat80_96 (by decide +kernel)
private theorem p80 : familyInterval 7 reps7 reps8 80 81 := singleton_family (join_interval (join_interval r80_0 r80_32) (join_interval r80_64 r80_96))
theorem residual_extension_7_80 : familyInterval 7 reps7 reps8 80 81 := p80
#print axioms residual_extension_7_80
end Erdos151.Order67.ResidualAtlas
