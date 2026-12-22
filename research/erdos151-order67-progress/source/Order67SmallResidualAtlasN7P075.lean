import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat75_0 : Array Nat := #[1113, 1874, 1193, 1954, 1113, 1874, 1370, 1874, 1193, 1954, 1193, 1954, 378, 378, 378, 378, 1113, 1874, 442, 442, 1113, 1874, 442, 442, 1338, 1874, 442, 442, 378, 378, 250, 59]
private theorem r75_0 : insertionInterval 7 (reps7[75]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat75_0 (by decide +kernel)
private def dat75_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r75_32 : insertionInterval 7 (reps7[75]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat75_32 (by decide +kernel)
private def dat75_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r75_64 : insertionInterval 7 (reps7[75]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat75_64 (by decide +kernel)
private def dat75_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r75_96 : insertionInterval 7 (reps7[75]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat75_96 (by decide +kernel)
private theorem p75 : familyInterval 7 reps7 reps8 75 76 := singleton_family (join_interval (join_interval r75_0 r75_32) (join_interval r75_64 r75_96))
theorem residual_extension_7_75 : familyInterval 7 reps7 reps8 75 76 := p75
#print axioms residual_extension_7_75
end Erdos151.Order67.ResidualAtlas
