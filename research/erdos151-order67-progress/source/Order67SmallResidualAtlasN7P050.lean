import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat50_0 : Array Nat := #[1113, 1874, 1193, 1954, 1113, 1874, 250, 250, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r50_0 : insertionInterval 7 (reps7[50]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat50_0 (by decide +kernel)
private def dat50_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r50_32 : insertionInterval 7 (reps7[50]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat50_32 (by decide +kernel)
private def dat50_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r50_64 : insertionInterval 7 (reps7[50]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat50_64 (by decide +kernel)
private def dat50_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r50_96 : insertionInterval 7 (reps7[50]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat50_96 (by decide +kernel)
private theorem p50 : familyInterval 7 reps7 reps8 50 51 := singleton_family (join_interval (join_interval r50_0 r50_32) (join_interval r50_64 r50_96))
theorem residual_extension_7_50 : familyInterval 7 reps7 reps8 50 51 := p50
#print axioms residual_extension_7_50
end Erdos151.Order67.ResidualAtlas
