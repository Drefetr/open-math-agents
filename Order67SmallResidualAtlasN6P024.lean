import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat24_0 : Array Nat := #[569, 48429752176115491316, 48465772177041525236, 48459175107265960428, 601, 48495236374239123908, 48497487624297087428, 48508414089800780076, 569, 48531124433785461188, 48533375683843424708, 48544442337095387436, 48536146487505617268, 48536138241168378236, 48536146487505617276, 58373697058691383436, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_0 : insertionInterval 6 (reps6[24]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat24_0 (by decide +kernel)
private def dat24_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r24_32 : insertionInterval 6 (reps6[24]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat24_32 (by decide +kernel)
private theorem p24 : familyInterval 6 reps6 reps7 24 25 := singleton_family (join_interval r24_0 r24_32)
private def dat25_0 : Array Nat := #[634, 978, 938, 9336704202352306412, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r25_0 : insertionInterval 6 (reps6[25]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat25_0 (by decide +kernel)
private def dat25_32 : Array Nat := #[43, 43, 43, 43, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19, 35, 35, 35, 35, 19, 19, 19, 19, 27, 27, 27, 27, 19, 19, 19, 19]
private theorem r25_32 : insertionInterval 6 (reps6[25]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat25_32 (by decide +kernel)
private theorem p25 : familyInterval 6 reps6 reps7 25 26 := singleton_family (join_interval r25_0 r25_32)
private def dat26_0 : Array Nat := #[569, 946, 12256831170701102164, 12256567287909913676, 21480062470069488724, 21479930528674124876, 48497487624297087436, 48497487624297087444, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r26_0 : insertionInterval 6 (reps6[26]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat26_0 (by decide +kernel)
private def dat26_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r26_32 : insertionInterval 6 (reps6[26]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat26_32 (by decide +kernel)
private theorem p26 : familyInterval 6 reps6 reps7 26 27 := singleton_family (join_interval r26_0 r26_32)
theorem residual_extension_6_24 : familyInterval 6 reps6 reps7 24 27 := (join_family p24 (join_family p25 p26))
#print axioms residual_extension_6_24
end Erdos151.Order67.ResidualAtlas
