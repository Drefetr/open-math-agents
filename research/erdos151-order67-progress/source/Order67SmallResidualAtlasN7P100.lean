import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat100_0 : Array Nat := #[1321, 1233, 1321, 3292892919947282588628, 1233, 1233, 1834, 1746, 1321, 378, 1321, 378, 7428419682891096721852, 378, 1834, 378, 1321, 1338, 1321, 1834, 1338, 1338, 1834, 1834, 1321, 378, 1321, 378, 1338, 250, 1834, 59]
private theorem r100_0 : insertionInterval 7 (reps7[100]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat100_0 (by decide +kernel)
private def dat100_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r100_32 : insertionInterval 7 (reps7[100]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat100_32 (by decide +kernel)
private def dat100_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r100_64 : insertionInterval 7 (reps7[100]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat100_64 (by decide +kernel)
private def dat100_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r100_96 : insertionInterval 7 (reps7[100]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat100_96 (by decide +kernel)
private theorem p100 : familyInterval 7 reps7 reps8 100 101 := singleton_family (join_interval (join_interval r100_0 r100_32) (join_interval r100_64 r100_96))
theorem residual_extension_7_100 : familyInterval 7 reps7 reps8 100 101 := p100
#print axioms residual_extension_7_100
end Erdos151.Order67.ResidualAtlas
