import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat57_0 : Array Nat := #[698, 946, 874, 11648581334062535068, 730, 21446153531343016348, 730, 48497487624297087716, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r57_0 : insertionInterval 6 (reps6[57]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat57_0 (by decide +kernel)
private def dat57_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 27, 27, 27, 27, 27, 27, 27, 27, 35, 35, 35, 35, 35, 35, 35, 35, 27, 27, 27, 27, 27, 27, 27, 27]
private theorem r57_32 : insertionInterval 6 (reps6[57]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat57_32 (by decide +kernel)
private theorem p57 : familyInterval 6 reps6 reps7 57 58 := singleton_family (join_interval r57_0 r57_32)
private def dat58_0 : Array Nat := #[569, 882, 48465821689424512132, 39886975704544414844, 601, 48502361243955235484, 48497487624297087724, 48643810734800142900, 569, 39897407355473105812, 47993471528373683308, 38816667137822755796, 698, 48544582524828912548, 48544590771166151596, 58373697058691383540, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_0 : insertionInterval 6 (reps6[58]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat58_0 (by decide +kernel)
private def dat58_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r58_32 : insertionInterval 6 (reps6[58]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat58_32 (by decide +kernel)
private theorem p58 : familyInterval 6 reps6 reps7 58 59 := singleton_family (join_interval r58_0 r58_32)
private def dat59_0 : Array Nat := #[569, 48536138241168378924, 681, 49618725738747396204, 601, 47495392829553279668, 713, 58303768119014916372, 569, 48071712844391940788, 681, 58339788119964451092, 793, 58335697936575922532, 58335697936575922540, 58335697936575922564, 569, 39999002264231480124, 250, 250, 601, 57831154039060464252, 250, 250, 569, 57833265101393658492, 250, 250, 793, 57833265101393658580, 250, 51]
private theorem r59_0 : insertionInterval 6 (reps6[59]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat59_0 (by decide +kernel)
private def dat59_32 : Array Nat := #[569, 49726785741927777452, 681, 49618725738747396868, 601, 49657120685050332396, 713, 58303768119014917092, 569, 49693008744596669676, 681, 58339788119964451812, 864, 864, 864, 51, 569, 49726785741927777508, 250, 250, 601, 58371585996358190212, 250, 51, 569, 58373697058691384452, 250, 51, 864, 51, 51, 51]
private theorem r59_32 : insertionInterval 6 (reps6[59]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat59_32 (by decide +kernel)
private theorem p59 : familyInterval 6 reps6 reps7 59 60 := singleton_family (join_interval r59_0 r59_32)
theorem residual_extension_6_57 : familyInterval 6 reps6 reps7 57 60 := (join_family p57 (join_family p58 p59))
#print axioms residual_extension_6_57
end Erdos151.Order67.ResidualAtlas
