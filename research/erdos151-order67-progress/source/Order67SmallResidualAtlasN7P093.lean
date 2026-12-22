import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat93_0 : Array Nat := #[1081, 1762, 1129, 1762, 1305, 14510793916118954151004, 1225, 14927496641558595863476, 1081, 8017489195355812139964, 378, 378, 1305, 7990482375575341632340, 378, 378, 1081, 10378095976038708810132, 1129, 1762, 1305, 14804924140273931420212, 1338, 17453581155285448819052, 1081, 9945934075296465553700, 250, 250, 1305, 14823873036801325170964, 250, 59]
private theorem r93_0 : insertionInterval 7 (reps7[93]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat93_0 (by decide +kernel)
private def dat93_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r93_32 : insertionInterval 7 (reps7[93]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat93_32 (by decide +kernel)
private def dat93_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r93_64 : insertionInterval 7 (reps7[93]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat93_64 (by decide +kernel)
private def dat93_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r93_96 : insertionInterval 7 (reps7[93]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat93_96 (by decide +kernel)
private theorem p93 : familyInterval 7 reps7 reps8 93 94 := singleton_family (join_interval (join_interval r93_0 r93_32) (join_interval r93_64 r93_96))
theorem residual_extension_7_93 : familyInterval 7 reps7 reps8 93 94 := p93
#print axioms residual_extension_7_93
end Erdos151.Order67.ResidualAtlas
