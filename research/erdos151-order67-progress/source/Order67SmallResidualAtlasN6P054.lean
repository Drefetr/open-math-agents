import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat54_0 : Array Nat := #[601, 46234247357512330396, 46844476311053962380, 46802024201204178108, 601, 47279264474581180844, 730, 49657112438713092252, 30699071644808350692, 30561588710736470700, 30597509789975188132, 30589329457555839588, 730, 47919180276062755468, 250, 250, 601, 39782840889550873724, 39818910402859893396, 39819421710125501220, 601, 48508298641088188980, 48508438828820791852, 49724674679594582332, 39888575459604628372, 48003886686627435524, 39886992197219353556, 31318173826576092236, 48536146487505617828, 49726777495590537628, 250, 51]
private theorem r54_0 : insertionInterval 6 (reps6[54]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat54_0 (by decide +kernel)
private def dat54_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r54_32 : insertionInterval 6 (reps6[54]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat54_32 (by decide +kernel)
private theorem p54 : familyInterval 6 reps6 reps7 54 55 := singleton_family (join_interval r54_0 r54_32)
private def dat55_0 : Array Nat := #[569, 48531124433785461852, 48533375683843425372, 48544442337095388180, 601, 47421497333252622724, 47421505579589861764, 49657120685050331308, 569, 48003886686627435492, 48004026874360038372, 48071712844391940772, 665, 48067482473270348396, 48067490719607587436, 58339920061360275780, 569, 48544318642037724132, 48544458829770327012, 48645921797133337252, 601, 48643802488462903916, 48643810734800142956, 58373697058691383620, 569, 48544318642037724140, 48544458829770327020, 58373697058691383668, 736, 736, 736, 51]
private theorem r55_0 : insertionInterval 6 (reps6[55]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat55_0 (by decide +kernel)
private def dat55_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r55_32 : insertionInterval 6 (reps6[55]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat55_32 (by decide +kernel)
private theorem p55 : familyInterval 6 reps6 reps7 55 56 := singleton_family (join_interval r55_0 r55_32)
private def dat56_0 : Array Nat := #[569, 946, 874, 38805320109104665564, 730, 47994914603026355164, 48535486746169246684, 48544590771166151564, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r56_0 : insertionInterval 6 (reps6[56]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat56_0 (by decide +kernel)
private def dat56_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r56_32 : insertionInterval 6 (reps6[56]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat56_32 (by decide +kernel)
private theorem p56 : familyInterval 6 reps6 reps7 56 57 := singleton_family (join_interval r56_0 r56_32)
theorem residual_extension_6_54 : familyInterval 6 reps6 reps7 54 57 := (join_family p54 (join_family p55 p56))
#print axioms residual_extension_6_54
end Erdos151.Order67.ResidualAtlas
