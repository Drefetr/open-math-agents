import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat63_0 : Array Nat := #[569, 48531124433785461996, 681, 48004010381685099372, 601, 48502361243955235996, 48502369490292474948, 49726785741927776684, 569, 48003886686627435548, 681, 48071564410321177236, 47995714532095329412, 48004150569418624036, 48071712844391940844, 58339920061360275788, 569, 39884740947161390052, 250, 250, 601, 39996891201898286028, 250, 250, 569, 39897407355473106028, 250, 250, 48544590771166151676, 40539434251728194644, 250, 51]
private theorem r63_0 : insertionInterval 6 (reps6[63]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat63_0 (by decide +kernel)
private def dat63_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r63_32 : insertionInterval 6 (reps6[63]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat63_32 (by decide +kernel)
private theorem p63 : familyInterval 6 reps6 reps7 63 64 := singleton_family (join_interval r63_0 r63_32)
private def dat64_0 : Array Nat := #[617, 48429752176115492092, 617, 48459175107265960700, 21480062470069488620, 21479971794719871932, 746, 48508438828820792180, 30701182707134172140, 30701092031784555452, 746, 48544458829770326900, 29012242169239966068, 29012242169239966076, 250, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_0 : insertionInterval 6 (reps6[64]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat64_0 (by decide +kernel)
private def dat64_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r64_32 : insertionInterval 6 (reps6[64]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat64_32 (by decide +kernel)
private theorem p64 : familyInterval 6 reps6 reps7 64 65 := singleton_family (join_interval r64_0 r64_32)
private def dat65_0 : Array Nat := #[634, 882, 746, 48459175107265960732, 730, 20933206650437770148, 730, 38240091486523233204, 826, 826, 30699121157191336868, 48004026874360038324, 922, 922, 922, 922, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_0 : insertionInterval 6 (reps6[65]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat65_0 (by decide +kernel)
private def dat65_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r65_32 : insertionInterval 6 (reps6[65]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat65_32 (by decide +kernel)
private theorem p65 : familyInterval 6 reps6 reps7 65 66 := singleton_family (join_interval r65_0 r65_32)
theorem residual_extension_6_63 : familyInterval 6 reps6 reps7 63 66 := (join_family p63 (join_family p64 p65))
#print axioms residual_extension_6_63
end Erdos151.Order67.ResidualAtlas
