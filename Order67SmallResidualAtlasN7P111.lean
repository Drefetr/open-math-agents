import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat111_0 : Array Nat := #[1177, 1361, 1193, 1633, 1177, 1361, 1434, 14758803365819655990244, 1177, 1434, 1193, 14916174749875193418724, 1177, 1434, 1434, 1434, 1305, 1361, 1633, 1633, 1305, 1361, 14779924940760680071884, 10394815327962930946988, 1305, 474, 14785838025236596523892, 474, 1305, 474, 1434, 59]
private theorem r111_0 : insertionInterval 7 (reps7[111]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat111_0 (by decide +kernel)
private def dat111_32 : Array Nat := #[1177, 1633, 1193, 1633, 1177, 14923576265779685368692, 442, 442, 1177, 14936683852857067707084, 1193, 12756608657625784128428, 1177, 1434, 442, 59, 1633, 1633, 1633, 1633, 14804924008332536056764, 14824913658588440302420, 442, 59, 14943848929781271790524, 474, 14971949281493106885460, 59, 15248652554208684311028, 59, 59, 59]
private theorem r111_32 : insertionInterval 7 (reps7[111]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat111_32 (by decide +kernel)
private def dat111_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r111_64 : insertionInterval 7 (reps7[111]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat111_64 (by decide +kernel)
private def dat111_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r111_96 : insertionInterval 7 (reps7[111]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat111_96 (by decide +kernel)
private theorem p111 : familyInterval 7 reps7 reps8 111 112 := singleton_family (join_interval (join_interval r111_0 r111_32) (join_interval r111_64 r111_96))
theorem residual_extension_7_111 : familyInterval 7 reps7 reps8 111 112 := p111
#print axioms residual_extension_7_111
end Erdos151.Order67.ResidualAtlas
