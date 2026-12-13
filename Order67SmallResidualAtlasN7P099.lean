import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat99_0 : Array Nat := #[1081, 1266, 1506, 1506, 1746, 1746, 1986, 1986, 1081, 378, 7280847982101232027844, 378, 1338, 378, 1986, 378, 1081, 698, 1338, 698, 9798213806846167288004, 698, 1986, 698, 1081, 250, 1338, 250, 1338, 250, 1338, 59]
private theorem r99_0 : insertionInterval 7 (reps7[99]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat99_0 (by decide +kernel)
private def dat99_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r99_32 : insertionInterval 7 (reps7[99]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat99_32 (by decide +kernel)
private def dat99_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r99_64 : insertionInterval 7 (reps7[99]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat99_64 (by decide +kernel)
private def dat99_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r99_96 : insertionInterval 7 (reps7[99]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat99_96 (by decide +kernel)
private theorem p99 : familyInterval 7 reps7 reps8 99 100 := singleton_family (join_interval (join_interval r99_0 r99_32) (join_interval r99_64 r99_96))
theorem residual_extension_7_99 : familyInterval 7 reps7 reps8 99 100 := p99
#print axioms residual_extension_7_99
end Erdos151.Order67.ResidualAtlas
