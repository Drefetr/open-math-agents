import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat44_0 : Array Nat := #[1113, 1809, 1129, 14943846818718945968564, 1113, 1809, 250, 250, 1177, 1809, 1193, 8174938691419426030756, 1177, 1809, 250, 250, 1113, 1809, 1129, 10536085904057732990116, 1113, 1809, 250, 250, 1305, 1809, 9947015071696038167740, 17149892173342079747020, 1305, 1809, 250, 59]
private theorem r44_0 : insertionInterval 7 (reps7[44]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat44_0 (by decide +kernel)
private def dat44_32 : Array Nat := #[1113, 12730055845440703173228, 1129, 12896690573683966149500, 1113, 1874, 250, 250, 1177, 1938, 1193, 17297430097140776993724, 1177, 1938, 250, 59, 1113, 1874, 1129, 17306617440380864463804, 1113, 1874, 250, 59, 1472, 1472, 1472, 59, 1472, 59, 59, 59]
private theorem r44_32 : insertionInterval 7 (reps7[44]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat44_32 (by decide +kernel)
private def dat44_64 : Array Nat := #[1113, 1242, 1129, 858, 1113, 1242, 250, 250, 1177, 1242, 1193, 858, 1177, 1242, 250, 59, 1113, 1242, 1129, 858, 1113, 1242, 250, 59, 1305, 1728, 1728, 59, 1305, 59, 59, 59]
private theorem r44_64 : insertionInterval 7 (reps7[44]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat44_64 (by decide +kernel)
private def dat44_96 : Array Nat := #[1113, 1242, 1129, 858, 1113, 1242, 250, 59, 1177, 1242, 1193, 59, 1177, 59, 59, 59, 1113, 1242, 1129, 59, 1113, 59, 59, 59, 1472, 59, 59, 59, 59, 59, 59, 59]
private theorem r44_96 : insertionInterval 7 (reps7[44]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat44_96 (by decide +kernel)
private theorem p44 : familyInterval 7 reps7 reps8 44 45 := singleton_family (join_interval (join_interval r44_0 r44_32) (join_interval r44_64 r44_96))
theorem residual_extension_7_44 : familyInterval 7 reps7 reps8 44 45 := p44
#print axioms residual_extension_7_44
end Erdos151.Order67.ResidualAtlas
