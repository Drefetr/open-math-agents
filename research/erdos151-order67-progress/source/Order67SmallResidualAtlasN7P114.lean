import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat114_0 : Array Nat := #[1081, 1361, 1193, 12452135809140973509724, 1113, 1361, 14943067836171119854652, 10377698833538234749876, 1081, 14805257555630197578812, 1193, 12730237265958796331956, 634, 634, 634, 634, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r114_0 : insertionInterval 7 (reps7[114]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat114_0 (by decide +kernel)
private def dat114_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r114_32 : insertionInterval 7 (reps7[114]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat114_32 (by decide +kernel)
private def dat114_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r114_64 : insertionInterval 7 (reps7[114]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat114_64 (by decide +kernel)
private def dat114_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r114_96 : insertionInterval 7 (reps7[114]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat114_96 (by decide +kernel)
private theorem p114 : familyInterval 7 reps7 reps8 114 115 := singleton_family (join_interval (join_interval r114_0 r114_32) (join_interval r114_64 r114_96))
theorem residual_extension_7_114 : familyInterval 7 reps7 reps8 114 115 := p114
#print axioms residual_extension_7_114
end Erdos151.Order67.ResidualAtlas
