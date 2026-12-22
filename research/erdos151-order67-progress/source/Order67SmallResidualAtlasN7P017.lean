import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat17_0 : Array Nat := #[1081, 1921, 1921, 1921, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r17_0 : insertionInterval 7 (reps7[17]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat17_0 (by decide +kernel)
private def dat17_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r17_32 : insertionInterval 7 (reps7[17]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat17_32 (by decide +kernel)
private def dat17_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r17_64 : insertionInterval 7 (reps7[17]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat17_64 (by decide +kernel)
private def dat17_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r17_96 : insertionInterval 7 (reps7[17]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat17_96 (by decide +kernel)
private theorem p17 : familyInterval 7 reps7 reps8 17 18 := singleton_family (join_interval (join_interval r17_0 r17_32) (join_interval r17_64 r17_96))
theorem residual_extension_7_17 : familyInterval 7 reps7 reps8 17 18 := p17
#print axioms residual_extension_7_17
end Erdos151.Order67.ResidualAtlas
