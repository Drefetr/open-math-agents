import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat0_0 : Array Nat := #[4430266372, 4304406540, 4430266380, 4430266388]
private theorem r0_0 : insertionInterval 2 (reps2[0]?.getD #[]) reps3 0 4 :=
  interval_of_certificate 2 _ _ 0 dat0_0 (by decide +kernel)
private theorem p0 : familyInterval 2 reps2 reps3 0 1 := singleton_family r0_0
private def dat1_0 : Array Nat := #[2164328460, 277352468, 2416508948, 4430266396]
private theorem r1_0 : insertionInterval 2 (reps2[1]?.getD #[]) reps3 0 4 :=
  interval_of_certificate 2 _ _ 0 dat1_0 (by decide +kernel)
private theorem p1 : familyInterval 2 reps2 reps3 1 2 := singleton_family r1_0
theorem residual_extension_2_0 : familyInterval 2 reps2 reps3 0 2 := (join_family p0 p1)
#print axioms residual_extension_2_0
end Erdos151.Order67.ResidualAtlas
