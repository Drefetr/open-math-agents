import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat78_0 : Array Nat := #[1113, 1361, 1193, 1697, 1113, 1361, 1370, 9799267756906791344156, 1193, 1697, 1193, 1697, 1370, 7415785766999378895844, 378, 378, 1113, 1361, 1370, 9620205469633429578724, 1113, 1361, 698, 698, 1370, 9891109786121383979724, 1370, 8154218350674203251652, 1370, 10506790560152590226372, 250, 59]
private theorem r78_0 : insertionInterval 7 (reps7[78]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat78_0 (by decide +kernel)
private def dat78_32 : Array Nat := #[1113, 1697, 1193, 1697, 1113, 12138181523309509747292, 1706, 1706, 1193, 1697, 1193, 1697, 1706, 1706, 378, 59, 1113, 1706, 1370, 1706, 1113, 10248542194293612219356, 442, 59, 1370, 1706, 474, 59, 1370, 59, 59, 59]
private theorem r78_32 : insertionInterval 7 (reps7[78]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat78_32 (by decide +kernel)
private def dat78_64 : Array Nat := #[1113, 1361, 1193, 14342533672045157491292, 1113, 1361, 1370, 1370, 1193, 1370, 1193, 8034322676591055997916, 1370, 1370, 378, 59, 1113, 1361, 1370, 1370, 1113, 1361, 698, 59, 1370, 1370, 730, 59, 1370, 59, 59, 59]
private theorem r78_64 : insertionInterval 7 (reps7[78]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat78_64 (by decide +kernel)
private def dat78_96 : Array Nat := #[1113, 1800, 1193, 1800, 1113, 1800, 1370, 59, 1193, 1800, 1193, 59, 1370, 59, 59, 59, 1113, 1800, 1370, 59, 1113, 59, 59, 59, 1370, 59, 59, 59, 59, 59, 59, 59]
private theorem r78_96 : insertionInterval 7 (reps7[78]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat78_96 (by decide +kernel)
private theorem p78 : familyInterval 7 reps7 reps8 78 79 := singleton_family (join_interval (join_interval r78_0 r78_32) (join_interval r78_64 r78_96))
theorem residual_extension_7_78 : familyInterval 7 reps7 reps8 78 79 := p78
#print axioms residual_extension_7_78
end Erdos151.Order67.ResidualAtlas
