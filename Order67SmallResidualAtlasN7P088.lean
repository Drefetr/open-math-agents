import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat88_0 : Array Nat := #[1081, 1954, 1386, 1954, 1113, 1986, 1482, 1986, 1081, 1954, 1450, 1954, 1594, 1954, 1450, 1954, 1081, 10376407126178435965068, 1146, 698, 1113, 1986, 1146, 698, 1081, 1954, 1146, 698, 1248, 1248, 1248, 59]
private theorem r88_0 : insertionInterval 7 (reps7[88]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat88_0 (by decide +kernel)
private def dat88_32 : Array Nat := #[1081, 1146, 378, 378, 1113, 1626, 378, 378, 1081, 1594, 378, 378, 1594, 1594, 378, 59, 1081, 1146, 378, 378, 1113, 1146, 378, 59, 1081, 1146, 378, 59, 1248, 59, 59, 59]
private theorem r88_32 : insertionInterval 7 (reps7[88]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat88_32 (by decide +kernel)
private def dat88_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r88_64 : insertionInterval 7 (reps7[88]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat88_64 (by decide +kernel)
private def dat88_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r88_96 : insertionInterval 7 (reps7[88]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat88_96 (by decide +kernel)
private theorem p88 : familyInterval 7 reps7 reps8 88 89 := singleton_family (join_interval (join_interval r88_0 r88_32) (join_interval r88_64 r88_96))
theorem residual_extension_7_88 : familyInterval 7 reps7 reps8 88 89 := p88
#print axioms residual_extension_7_88
end Erdos151.Order67.ResidualAtlas
