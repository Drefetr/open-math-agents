import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat91_0 : Array Nat := #[1321, 1681, 1321, 1386, 1353, 1681, 1353, 1746, 1321, 1681, 1321, 1714, 1681, 1681, 14629034648347783857188, 1714, 1321, 10333171777555403942188, 1321, 1386, 1353, 1746, 1353, 1386, 1321, 1714, 1321, 1386, 1248, 1248, 1248, 59]
private theorem r91_0 : insertionInterval 7 (reps7[91]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat91_0 (by decide +kernel)
private def dat91_32 : Array Nat := #[1681, 1681, 1386, 378, 1681, 1681, 1746, 378, 1681, 1681, 1714, 378, 1681, 1681, 1714, 59, 1386, 1714, 1386, 378, 1386, 1746, 1386, 59, 1386, 1714, 1386, 59, 1248, 59, 59, 59]
private theorem r91_32 : insertionInterval 7 (reps7[91]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat91_32 (by decide +kernel)
private def dat91_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r91_64 : insertionInterval 7 (reps7[91]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat91_64 (by decide +kernel)
private def dat91_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r91_96 : insertionInterval 7 (reps7[91]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat91_96 (by decide +kernel)
private theorem p91 : familyInterval 7 reps7 reps8 91 92 := singleton_family (join_interval (join_interval r91_0 r91_32) (join_interval r91_64 r91_96))
theorem residual_extension_7_91 : familyInterval 7 reps7 reps8 91 92 := p91
#print axioms residual_extension_7_91
end Erdos151.Order67.ResidualAtlas
