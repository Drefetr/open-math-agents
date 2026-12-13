import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat92_0 : Array Nat := #[1386, 1394, 1386, 378, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r92_0 : insertionInterval 7 (reps7[92]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat92_0 (by decide +kernel)
private def dat92_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r92_32 : insertionInterval 7 (reps7[92]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat92_32 (by decide +kernel)
private def dat92_64 : Array Nat := #[51, 51, 51, 51, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r92_64 : insertionInterval 7 (reps7[92]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat92_64 (by decide +kernel)
private def dat92_96 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r92_96 : insertionInterval 7 (reps7[92]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat92_96 (by decide +kernel)
private theorem p92 : familyInterval 7 reps7 reps8 92 93 := singleton_family (join_interval (join_interval r92_0 r92_32) (join_interval r92_64 r92_96))
theorem residual_extension_7_92 : familyInterval 7 reps7 reps8 92 93 := p92
#print axioms residual_extension_7_92
end Erdos151.Order67.ResidualAtlas
