import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat96_0 : Array Nat := #[1081, 1329, 1193, 14918234883371530099692, 1113, 1361, 1225, 14512444504073789606924, 1081, 1329, 1193, 14660018447867420183564, 1673, 14971343406605478167420, 1673, 17460532883524378820908, 1081, 1329, 250, 250, 1113, 1361, 250, 250, 1081, 1329, 250, 250, 14946010658152157053692, 17462261843569226580228, 250, 59]
private theorem r96_0 : insertionInterval 7 (reps7[96]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat96_0 (by decide +kernel)
private def dat96_32 : Array Nat := #[1081, 378, 1193, 378, 1113, 378, 1225, 378, 1081, 378, 1193, 378, 1673, 378, 1673, 59, 1081, 378, 250, 250, 1113, 378, 250, 59, 1081, 378, 250, 59, 1706, 59, 59, 59]
private theorem r96_32 : insertionInterval 7 (reps7[96]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat96_32 (by decide +kernel)
private def dat96_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r96_64 : insertionInterval 7 (reps7[96]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat96_64 (by decide +kernel)
private def dat96_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r96_96 : insertionInterval 7 (reps7[96]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat96_96 (by decide +kernel)
private theorem p96 : familyInterval 7 reps7 reps8 96 97 := singleton_family (join_interval (join_interval r96_0 r96_32) (join_interval r96_64 r96_96))
theorem residual_extension_7_96 : familyInterval 7 reps7 reps8 96 97 := p96
#print axioms residual_extension_7_96
end Erdos151.Order67.ResidualAtlas
