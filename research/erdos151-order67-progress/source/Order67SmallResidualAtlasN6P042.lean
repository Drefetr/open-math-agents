import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat42_0 : Array Nat := #[698, 2490661027509253036, 12256567287909913516, 9412966333400426900, 858, 18602288692147071220, 858, 18593869214061275364, 698, 698, 28435748946981851380, 28427337717254363364, 698, 698, 858, 58373697058691383516, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r42_0 : insertionInterval 6 (reps6[42]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat42_0 (by decide +kernel)
private def dat42_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r42_32 : insertionInterval 6 (reps6[42]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat42_32 (by decide +kernel)
private theorem p42 : familyInterval 6 reps6 reps7 42 43 := singleton_family (join_interval r42_0 r42_32)
private def dat43_0 : Array Nat := #[569, 48429752176115491876, 874, 39812263820701342500, 21480062470069488748, 47420705650520888308, 39850576337732469716, 39861527542256173980, 569, 30696869907133372748, 698, 48003878440289734972, 698, 47995706285758089620, 698, 58373697058691383524, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r43_0 : insertionInterval 6 (reps6[43]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat43_0 (by decide +kernel)
private def dat43_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r43_32 : insertionInterval 6 (reps6[43]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat43_32 (by decide +kernel)
private theorem p43 : familyInterval 6 reps6 reps7 43 44 := singleton_family (join_interval r43_0 r43_32)
private def dat44_0 : Array Nat := #[569, 882, 46844525823436948476, 46844525823436948484, 47420845838253491196, 47420845838253491204, 47315292721844454484, 47315688580381803596, 569, 47995054790758957532, 698, 47993471528373682588, 698, 47995714532095328668, 698, 58373697058691383532, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_0 : insertionInterval 6 (reps6[44]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat44_0 (by decide +kernel)
private def dat44_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r44_32 : insertionInterval 6 (reps6[44]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat44_32 (by decide +kernel)
private theorem p44 : familyInterval 6 reps6 reps7 44 45 := singleton_family (join_interval r44_0 r44_32)
theorem residual_extension_6_42 : familyInterval 6 reps6 reps7 42 45 := (join_family p42 (join_family p43 p44))
#print axioms residual_extension_6_42
end Erdos151.Order67.ResidualAtlas
