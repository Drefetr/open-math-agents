import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat0_0 : Array Nat := #[8421380, 8421388]
private theorem r0_0 : insertionInterval 1 (reps1[0]?.getD #[]) reps2 0 2 :=
  interval_of_certificate 1 _ _ 0 dat0_0 (by decide +kernel)
private theorem p0 : familyInterval 1 reps1 reps2 0 1 := singleton_family r0_0
theorem residual_extension_1_0 : familyInterval 1 reps1 reps2 0 1 := p0
#print axioms residual_extension_1_0
end Erdos151.Order67.ResidualAtlas
