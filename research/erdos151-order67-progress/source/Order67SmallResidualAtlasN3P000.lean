import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat0_0 : Array Nat := #[121, 1653722320916, 1687947902996, 1683920848932, 1720160649236, 1718147352612, 1720160649252, 1720160649268]
private theorem r0_0 : insertionInterval 3 (reps3[0]?.getD #[]) reps4 0 8 :=
  interval_of_certificate 3 _ _ 0 dat0_0 (by decide +kernel)
private theorem p0 : familyInterval 3 reps3 reps4 0 1 := singleton_family r0_0
private def dat1_0 : Array Nat := #[1140323844116, 1720160649220, 657147396132, 1687947903004, 1204756709412, 1720160649244, 1720160649260, 1720160649276]
private theorem r1_0 : insertionInterval 3 (reps3[1]?.getD #[]) reps4 0 8 :=
  interval_of_certificate 3 _ _ 0 dat1_0 (by decide +kernel)
private theorem p1 : familyInterval 3 reps3 reps4 1 2 := singleton_family r1_0
private def dat2_0 : Array Nat := #[1134275659812, 1106098262044, 1140323844124, 1720160649228, 1204756709428, 1202743412796, 1204756709436, 1720160649284]
private theorem r2_0 : insertionInterval 3 (reps3[2]?.getD #[]) reps4 0 8 :=
  interval_of_certificate 3 _ _ 0 dat2_0 (by decide +kernel)
private theorem p2 : familyInterval 3 reps3 reps4 2 3 := singleton_family r2_0
private def dat3_0 : Array Nat := #[1134275659820, 71270701116, 618879092796, 556475191364, 1134275659836, 1106098262084, 1140323844164, 120]
private theorem r3_0 : insertionInterval 3 (reps3[3]?.getD #[]) reps4 0 8 :=
  interval_of_certificate 3 _ _ 0 dat3_0 (by decide +kernel)
private theorem p3 : familyInterval 3 reps3 reps4 3 4 := singleton_family r3_0
theorem residual_extension_3_0 : familyInterval 3 reps3 reps4 0 4 := (join_family (join_family p0 p1) (join_family p2 p3))
#print axioms residual_extension_3_0
end Erdos151.Order67.ResidualAtlas
