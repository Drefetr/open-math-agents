import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat66_0 : Array Nat := #[569, 754, 48465821689424512228, 48472270393823073156, 601, 48508298641088189284, 48497883482834437268, 47495104207734246092, 569, 48544318642037724004, 48533903483783971988, 48071564410321177292, 826, 48645913550796098244, 48645921797133337332, 58373697058691383548, 569, 250, 634, 250, 601, 250, 858, 250, 569, 250, 826, 250, 826, 250, 826, 51]
private theorem r66_0 : insertionInterval 6 (reps6[66]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat66_0 (by decide +kernel)
private def dat66_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r66_32 : insertionInterval 6 (reps6[66]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat66_32 (by decide +kernel)
private theorem p66 : familyInterval 6 reps6 reps7 66 67 := singleton_family (join_interval r66_0 r66_32)
private def dat67_0 : Array Nat := #[754, 754, 12223054173369993964, 12112751166594687540, 21480062470069488364, 21338225469935395380, 19212781530375162844, 47306691826210708364, 30699071644808350316, 754, 28436012829773039948, 11133515148143302972, 29012332844589583268, 21446194797388764084, 28330509223608877468, 57252327137221903076, 39888525947221641836, 754, 37657133067191618468, 12256600307617960884, 38233453082008160588, 20933206650437769532, 38094172478763565468, 57830890156261442276, 38807711546896613700, 250, 30023581208925044980, 250, 38706380553133818100, 250, 38698068275292635372, 51]
private theorem r67_0 : insertionInterval 6 (reps6[67]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat67_0 (by decide +kernel)
private def dat67_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r67_32 : insertionInterval 6 (reps6[67]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat67_32 (by decide +kernel)
private theorem p67 : familyInterval 6 reps6 reps7 67 68 := singleton_family (join_interval r67_0 r67_32)
private def dat68_0 : Array Nat := #[569, 754, 48465821689424512204, 48465821689424512212, 21480062470069488772, 47386928653189780604, 21475889857793459236, 47495128946754257700, 569, 30701092031784555164, 826, 48071712844391940892, 826, 47932374450090019804, 826, 58335697936575922588, 569, 250, 39818910402859893356, 250, 634, 250, 38229280469732131756, 250, 569, 250, 826, 250, 826, 250, 826, 51]
private theorem r68_0 : insertionInterval 6 (reps6[68]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat68_0 (by decide +kernel)
private def dat68_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r68_32 : insertionInterval 6 (reps6[68]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat68_32 (by decide +kernel)
private theorem p68 : familyInterval 6 reps6 reps7 68 69 := singleton_family (join_interval r68_0 r68_32)
theorem residual_extension_6_66 : familyInterval 6 reps6 reps7 66 69 := (join_family p66 (join_family p67 p68))
#print axioms residual_extension_6_66
end Erdos151.Order67.ResidualAtlas
