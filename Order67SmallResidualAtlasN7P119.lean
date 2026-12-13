import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat119_0 : Array Nat := #[1177, 1633, 1633, 1633, 1177, 5656240651726352816612, 1434, 1762, 1177, 1434, 8017457661362327093732, 1762, 1177, 1434, 1434, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r119_0 : insertionInterval 7 (reps7[119]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat119_0 (by decide +kernel)
private def dat119_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r119_32 : insertionInterval 7 (reps7[119]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat119_32 (by decide +kernel)
private def dat119_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r119_64 : insertionInterval 7 (reps7[119]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat119_64 (by decide +kernel)
private def dat119_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r119_96 : insertionInterval 7 (reps7[119]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat119_96 (by decide +kernel)
private theorem p119 : familyInterval 7 reps7 reps8 119 120 := singleton_family (join_interval (join_interval r119_0 r119_32) (join_interval r119_64 r119_96))
theorem residual_extension_7_119 : familyInterval 7 reps7 reps8 119 120 := p119
#print axioms residual_extension_7_119
end Erdos151.Order67.ResidualAtlas
