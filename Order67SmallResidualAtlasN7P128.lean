import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat128_0 : Array Nat := #[1321, 1617, 1321, 1386, 1617, 1617, 5656275747587755707212, 1746, 1321, 7879070268578239388492, 1321, 1450, 1450, 1746, 1450, 1450, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r128_0 : insertionInterval 7 (reps7[128]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat128_0 (by decide +kernel)
private def dat128_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r128_32 : insertionInterval 7 (reps7[128]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat128_32 (by decide +kernel)
private def dat128_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r128_64 : insertionInterval 7 (reps7[128]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat128_64 (by decide +kernel)
private def dat128_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r128_96 : insertionInterval 7 (reps7[128]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat128_96 (by decide +kernel)
private theorem p128 : familyInterval 7 reps7 reps8 128 129 := singleton_family (join_interval (join_interval r128_0 r128_32) (join_interval r128_64 r128_96))
theorem residual_extension_7_128 : familyInterval 7 reps7 reps8 128 129 := p128
#print axioms residual_extension_7_128
end Erdos151.Order67.ResidualAtlas
