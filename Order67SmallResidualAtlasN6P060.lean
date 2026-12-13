import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat60_0 : Array Nat := #[617, 625, 617, 250, 21480062470069488460, 48495632232776473428, 48497883482834436948, 250, 30701182707134171980, 48531652233726008148, 48533903483783971668, 250, 29013042098308940196, 58373688812354144380, 58373697058691383420, 250, 617, 625, 617, 250, 874, 882, 874, 250, 874, 882, 874, 250, 874, 882, 874, 51]
private theorem r60_0 : insertionInterval 6 (reps6[60]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat60_0 (by decide +kernel)
private def dat60_32 : Array Nat := #[617, 625, 617, 250, 746, 754, 746, 250, 746, 754, 746, 250, 746, 754, 746, 51, 617, 625, 617, 250, 928, 928, 928, 51, 960, 960, 960, 51, 928, 51, 51, 51]
private theorem r60_32 : insertionInterval 6 (reps6[60]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat60_32 (by decide +kernel)
private theorem p60 : familyInterval 6 reps6 reps7 60 61 := singleton_family (join_interval r60_0 r60_32)
private def dat61_0 : Array Nat := #[569, 48429793442161239212, 681, 49618725738747396244, 601, 47427434730385576972, 713, 49650523615141134644, 569, 48003886686627435532, 681, 49686543616090669364, 47928160537551078492, 49688778373475076580, 49688390795492131204, 58335697936575922572, 569, 48645913550796098308, 250, 250, 601, 48643802488462904084, 250, 250, 569, 48645913550796098324, 250, 250, 48645921797133337300, 58373688812354144756, 250, 51]
private theorem r61_0 : insertionInterval 6 (reps6[61]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat61_0 (by decide +kernel)
private def dat61_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r61_32 : insertionInterval 6 (reps6[61]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat61_32 (by decide +kernel)
private theorem p61 : familyInterval 6 reps6 reps7 61 62 := singleton_family (join_interval r61_0 r61_32)
private def dat62_0 : Array Nat := #[569, 48535305292390896860, 713, 46774860766559502780, 713, 47421497333252623524, 713, 47488795759644082748, 569, 30701092031784555180, 746, 48071580902996116108, 47927500796214707308, 47932382696427258868, 47380999570828395436, 58335697936575922580, 569, 39888435271872025260, 746, 48645789855737512588, 48501709748956103788, 48508702711619814388, 47417019572131824556, 58371585996358189460, 569, 38816807325556279748, 250, 250, 48536146487505618004, 58373697058691383756, 250, 51]
private theorem r62_0 : insertionInterval 6 (reps6[62]?.getD #[]) reps7 0 32 :=
  interval_of_certificate 6 _ _ 0 dat62_0 (by decide +kernel)
private def dat62_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r62_32 : insertionInterval 6 (reps6[62]?.getD #[]) reps7 32 64 :=
  interval_of_certificate 6 _ _ 32 dat62_32 (by decide +kernel)
private theorem p62 : familyInterval 6 reps6 reps7 62 63 := singleton_family (join_interval r62_0 r62_32)
theorem residual_extension_6_60 : familyInterval 6 reps6 reps7 60 63 := (join_family p60 (join_family p61 p62))
#print axioms residual_extension_6_60
end Erdos151.Order67.ResidualAtlas
