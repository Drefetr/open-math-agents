import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat0_0 : Array Nat := #[440363032053764, 18285959127052, 167267660861452, 143044162754588, 308003003699212, 283779505592348, 581195521392740, 564090805196924, 440492015288332, 589409662013540, 433276603432988, 573400162601084, 442038337699868, 582194109614204, 590472666972284, 590472666972308]
private theorem r0_0 : insertionInterval 4 (reps4[0]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat0_0 (by decide +kernel)
private theorem p0 : familyInterval 4 reps4 reps5 0 1 := singleton_family r0_0
private def dat1_0 : Array Nat := #[440363032053796, 10522687283244, 142464082647084, 143044162754612, 308421628856364, 283167212738644, 291928946083924, 143011942635580, 440363032053804, 423354961008724, 432116694354004, 143044162754620, 442038337699892, 442006125414460, 442038337699900, 590472666972316]
private theorem r1_0 : insertionInterval 4 (reps4[1]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat1_0 (by decide +kernel)
private theorem p1 : familyInterval 4 reps4 reps5 1 2 := singleton_family r1_0
private def dat2_0 : Array Nat := #[185, 590440454686724, 590472666972164, 590472666972172, 217, 582194109614148, 582226321899588, 582226321899596, 185, 590440454686788, 590472666972228, 590472666972236, 590472666972252, 590440454686852, 590472666972292, 590472666972324]
private theorem r2_0 : insertionInterval 4 (reps4[2]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat2_0 (by decide +kernel)
private theorem p2 : familyInterval 4 reps4 reps5 2 3 := singleton_family r2_0
private def dat3_0 : Array Nat := #[440363032053828, 283263983687708, 432245677588508, 590472666972180, 308003003699276, 283779505592364, 310096934502524, 582194109614164, 440492015288396, 442006125414524, 433276603433004, 590472666972244, 442038337699948, 318311185254516, 458531145810036, 590472666972332]
private theorem r3_0 : insertionInterval 4 (reps4[3]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat3_0 (by decide +kernel)
private theorem p3 : familyInterval 4 reps4 reps5 3 4 := singleton_family r3_0
private def dat4_0 : Array Nat := #[185, 457468140851212, 433276603433028, 589957270405148, 442038337699908, 590472666972188, 590472666972196, 590472666972204, 185, 457468140851276, 458015749243012, 589957270405228, 458531145810052, 590472666972268, 590472666972300, 590472666972340]
private theorem r4_0 : insertionInterval 4 (reps4[4]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat4_0 (by decide +kernel)
private theorem p4 : familyInterval 4 reps4 reps5 4 5 := singleton_family r4_0
private def dat5_0 : Array Nat := #[440492015288412, 440492015288420, 168362878566532, 177640267448444, 308550612091012, 318343397539964, 292573451223180, 581195521392756, 440492015288452, 458531145810044, 433276603433100, 589957270405236, 442038337699980, 590472666972276, 240, 240]
private theorem r5_0 : insertionInterval 4 (reps4[5]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat5_0 (by decide +kernel)
private theorem p5 : familyInterval 4 reps4 reps5 5 6 := singleton_family r5_0
private def dat6_0 : Array Nat := #[185, 424482657802316, 433276603433036, 457951324211244, 442038337699916, 458498933524524, 458531145809964, 590472666972212, 185, 457468140851364, 458015749243044, 457951324211380, 458531145810084, 458498933524660, 458531145810100, 590472666972348]
private theorem r6_0 : insertionInterval 4 (reps4[6]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat6_0 (by decide +kernel)
private theorem p6 : familyInterval 4 reps4 reps5 6 7 := singleton_family r6_0
private def dat7_0 : Array Nat := #[440363032053892, 423354961008764, 432245677588588, 433212178401364, 440492015288428, 442006125414484, 440492015288436, 590472666972220, 440492015288484, 458531145810068, 433276603433140, 458015749243052, 442038337700020, 458531145810092, 240, 240]
private theorem r7_0 : insertionInterval 4 (reps4[7]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat7_0 (by decide +kernel)
private theorem p7 : familyInterval 4 reps4 reps5 7 8 := singleton_family r7_0
private def dat8_0 : Array Nat := #[440363032053900, 27530766622836, 168233895331956, 142464082647100, 308421628856500, 308003003699372, 308550612091052, 318343397539996, 440363032053940, 439944406896812, 440492015288492, 458531145810076, 442038337700028, 232, 240, 232]
private theorem r8_0 : insertionInterval 4 (reps4[8]?.getD #[]) reps5 0 16 :=
  interval_of_certificate 4 _ _ 0 dat8_0 (by decide +kernel)
private theorem p8 : familyInterval 4 reps4 reps5 8 9 := singleton_family r8_0
theorem residual_extension_4_0 : familyInterval 4 reps4 reps5 0 9 := (join_family (join_family (join_family p0 p1) (join_family p2 p3)) (join_family (join_family p4 p5) (join_family p6 (join_family p7 p8))))
#print axioms residual_extension_4_0
end Erdos151.Order67.ResidualAtlas
