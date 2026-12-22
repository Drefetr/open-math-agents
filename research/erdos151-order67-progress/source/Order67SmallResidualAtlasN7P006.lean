import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat6_0 : Array Nat := #[1113, 1874, 1193, 1954, 1113, 1874, 1874, 1874, 1193, 1954, 1193, 1954, 1874, 1874, 1874, 1874, 1113, 1874, 1874, 1874, 1113, 1874, 1874, 1874, 1874, 1874, 1874, 1874, 1874, 1874, 250, 59]
private theorem r6_0 : insertionInterval 7 (reps7[6]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat6_0 (by decide +kernel)
private def dat6_32 : Array Nat := #[1113, 1874, 1193, 1954, 1113, 1874, 12113898105356726468740, 1874, 1193, 1954, 1193, 1954, 1954, 378, 1954, 59, 1113, 1874, 1874, 442, 1113, 1874, 1874, 59, 1472, 1472, 1472, 59, 1472, 59, 59, 59]
private theorem r6_32 : insertionInterval 7 (reps7[6]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat6_32 (by decide +kernel)
private def dat6_64 : Array Nat := #[1113, 1874, 1193, 1954, 1113, 1874, 1584, 1584, 1193, 1954, 1193, 1954, 1874, 746, 1584, 59, 1113, 1874, 1954, 730, 1113, 1874, 1584, 59, 14788022974195705643140, 1874, 1954, 59, 1874, 59, 59, 59]
private theorem r6_64 : insertionInterval 7 (reps7[6]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat6_64 (by decide +kernel)
private def dat6_96 : Array Nat := #[1113, 858, 1193, 858, 1113, 858, 1584, 59, 1193, 858, 1193, 59, 14925406689306788528492, 59, 59, 59, 1113, 858, 12729087000874258137452, 59, 1113, 59, 59, 59, 1472, 59, 59, 59, 59, 59, 59, 59]
private theorem r6_96 : insertionInterval 7 (reps7[6]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat6_96 (by decide +kernel)
private theorem p6 : familyInterval 7 reps7 reps8 6 7 := singleton_family (join_interval (join_interval r6_0 r6_32) (join_interval r6_64 r6_96))
theorem residual_extension_7_6 : familyInterval 7 reps7 reps8 6 7 := p6
#print axioms residual_extension_7_6
end Erdos151.Order67.ResidualAtlas
