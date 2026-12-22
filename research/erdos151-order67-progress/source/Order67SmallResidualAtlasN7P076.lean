import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat76_0 : Array Nat := #[1081, 1729, 1321, 1729, 1729, 1729, 1729, 1729, 1081, 8015259121342001226068, 1321, 7981244234348544299484, 1338, 1746, 1338, 17322756511891835650332, 1081, 1338, 1321, 10342406224972884379836, 1338, 1338, 10340740860129080148204, 15239933866803041763580, 1081, 1338, 1321, 1338, 1338, 250, 1338, 59]
private theorem r76_0 : insertionInterval 7 (reps7[76]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat76_0 (by decide +kernel)
private def dat76_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r76_32 : insertionInterval 7 (reps7[76]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat76_32 (by decide +kernel)
private def dat76_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r76_64 : insertionInterval 7 (reps7[76]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat76_64 (by decide +kernel)
private def dat76_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r76_96 : insertionInterval 7 (reps7[76]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat76_96 (by decide +kernel)
private theorem p76 : familyInterval 7 reps7 reps8 76 77 := singleton_family (join_interval (join_interval r76_0 r76_32) (join_interval r76_64 r76_96))
theorem residual_extension_7_76 : familyInterval 7 reps7 reps8 76 77 := p76
#print axioms residual_extension_7_76
end Erdos151.Order67.ResidualAtlas
