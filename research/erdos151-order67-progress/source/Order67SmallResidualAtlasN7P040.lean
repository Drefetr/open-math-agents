import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat40_0 : Array Nat := #[1081, 1890, 1890, 1890, 1113, 12712120259924550228260, 12712156279925476262180, 12141670846584344086884, 1081, 14934950669038973360420, 14934986689039899394340, 14649851571157130611044, 1177, 14933952137108714948828, 14933952269050110312668, 17462261843569226580052, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_0 : insertionInterval 7 (reps7[40]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat40_0 (by decide +kernel)
private def dat40_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_32 : insertionInterval 7 (reps7[40]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat40_32 (by decide +kernel)
private def dat40_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_64 : insertionInterval 7 (reps7[40]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat40_64 (by decide +kernel)
private def dat40_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r40_96 : insertionInterval 7 (reps7[40]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat40_96 (by decide +kernel)
private theorem p40 : familyInterval 7 reps7 reps8 40 41 := singleton_family (join_interval (join_interval r40_0 r40_32) (join_interval r40_64 r40_96))
theorem residual_extension_7_40 : familyInterval 7 reps7 reps8 40 41 := p40
#print axioms residual_extension_7_40
end Erdos151.Order67.ResidualAtlas
