import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat145_0 : Array Nat := #[1081, 1361, 1193, 14933375685152502582436, 1113, 1361, 14924144272936847147916, 15248652554208684311132, 1081, 8017432065281387174724, 1193, 8019190581297630251836, 250, 250, 250, 250, 1081, 1361, 1577, 10380439388810478420884, 1113, 1361, 1626, 17453581155285448819076, 1081, 10360981594864630633532, 1577, 17028833304330134684492, 250, 250, 250, 59]
private theorem r145_0 : insertionInterval 7 (reps7[145]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat145_0 (by decide +kernel)
private def dat145_32 : Array Nat := #[1081, 1210, 1193, 474, 1113, 442, 1706, 442, 1081, 1210, 1193, 474, 250, 250, 250, 59, 1081, 1594, 1577, 1594, 1113, 442, 1594, 59, 1081, 1210, 1577, 59, 250, 59, 59, 59]
private theorem r145_32 : insertionInterval 7 (reps7[145]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat145_32 (by decide +kernel)
private def dat145_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r145_64 : insertionInterval 7 (reps7[145]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat145_64 (by decide +kernel)
private def dat145_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r145_96 : insertionInterval 7 (reps7[145]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat145_96 (by decide +kernel)
private theorem p145 : familyInterval 7 reps7 reps8 145 146 := singleton_family (join_interval (join_interval r145_0 r145_32) (join_interval r145_64 r145_96))
theorem residual_extension_7_145 : familyInterval 7 reps7 reps8 145 146 := p145
#print axioms residual_extension_7_145
end Erdos151.Order67.ResidualAtlas
