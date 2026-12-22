import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat21_0 : Array Nat := #[569, 48535305292390896100, 46844525823436948180, 46844525823436948188, 601, 47421497333252623020, 47315292721844454348, 47495128946754257508, 569, 47995706285758089900, 47891612736683115468, 48071580902996116068, 47927500796214707180, 47932382696427258812, 47921431526120719460, 58335697936575922556, 569, 48536138241168378252, 634, 48645921797133336828, 601, 48508694465282574668, 634, 49724674679594582260, 569, 48544582524828911948, 634, 49726785741927776500, 736, 736, 736, 51]
private theorem r21_0 : insertionInterval 6 (reps6[21]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat21_0 (by decide +kernel)
private def dat21_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r21_32 : insertionInterval 6 (reps6[21]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat21_32 (by decide +kernel)
private theorem p21 : familyInterval 6 reps6 reps7 21 22 := singleton_family (join_interval r21_0 r21_32)
private def dat22_0 : Array Nat := #[634, 978, 938, 994, 922, 978, 922, 978, 922, 922, 938, 938, 922, 922, 922, 922, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_0 : insertionInterval 6 (reps6[22]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat22_0 (by decide +kernel)
private def dat22_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r22_32 : insertionInterval 6 (reps6[22]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat22_32 (by decide +kernel)
private theorem p22 : familyInterval 6 reps6 reps7 22 23 := singleton_family (join_interval r22_0 r22_32)
private def dat23_0 : Array Nat := #[634, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r23_0 : insertionInterval 6 (reps6[23]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat23_0 (by decide +kernel)
private def dat23_32 : Array Nat := #[43, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3, 35, 3, 11, 3, 19, 3, 11, 3, 27, 3, 11, 3, 19, 3, 11, 3]
private theorem r23_32 : insertionInterval 6 (reps6[23]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat23_32 (by decide +kernel)
private theorem p23 : familyInterval 6 reps6 reps7 23 24 := singleton_family (join_interval r23_0 r23_32)
theorem residual_extension_6_21 : familyInterval 6 reps6 reps7 21 24 := (join_family p21 (join_family p22 p23))
#print axioms residual_extension_6_21
end Erdos151.Order67.ResidualAtlas
