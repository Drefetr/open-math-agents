import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat85_0 : Array Nat := #[1113, 1697, 1129, 1697, 1113, 14923567820980636623676, 1370, 1762, 1305, 1697, 1697, 1697, 1305, 14657107423762541714476, 14935202018496594609092, 17461721411613816291516, 1113, 1370, 1129, 1762, 1113, 1370, 1370, 250, 1305, 1370, 10378074997906605703716, 12896690309801174960708, 1305, 1370, 1370, 59]
private theorem r85_0 : insertionInterval 7 (reps7[85]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat85_0 (by decide +kernel)
private def dat85_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r85_32 : insertionInterval 7 (reps7[85]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat85_32 (by decide +kernel)
private def dat85_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r85_64 : insertionInterval 7 (reps7[85]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat85_64 (by decide +kernel)
private def dat85_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r85_96 : insertionInterval 7 (reps7[85]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat85_96 (by decide +kernel)
private theorem p85 : familyInterval 7 reps7 reps8 85 86 := singleton_family (join_interval (join_interval r85_0 r85_32) (join_interval r85_64 r85_96))
theorem residual_extension_7_85 : familyInterval 7 reps7 reps8 85 86 := p85
#print axioms residual_extension_7_85
end Erdos151.Order67.ResidualAtlas
