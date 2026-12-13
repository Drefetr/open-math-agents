import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat47_0 : Array Nat := #[1113, 1825, 1825, 1825, 1113, 5656341190519849259212, 1242, 1890, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r47_0 : insertionInterval 7 (reps7[47]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat47_0 (by decide +kernel)
private def dat47_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r47_32 : insertionInterval 7 (reps7[47]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat47_32 (by decide +kernel)
private def dat47_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r47_64 : insertionInterval 7 (reps7[47]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat47_64 (by decide +kernel)
private def dat47_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r47_96 : insertionInterval 7 (reps7[47]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat47_96 (by decide +kernel)
private theorem p47 : familyInterval 7 reps7 reps8 47 48 := singleton_family (join_interval (join_interval r47_0 r47_32) (join_interval r47_64 r47_96))
theorem residual_extension_7_47 : familyInterval 7 reps7 reps8 47 48 := p47
#print axioms residual_extension_7_47
end Erdos151.Order67.ResidualAtlas
