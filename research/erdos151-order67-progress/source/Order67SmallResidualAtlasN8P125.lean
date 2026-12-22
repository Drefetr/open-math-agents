import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat125_0 : Array Nat := #[2137, 2385, 2153, 2401, 2137, 2385, 3145, 4470919500339706389958884, 2201, 2705, 2217, 2721, 2201, 2705, 3209, 5112459854743092308514860, 2137, 2385, 2153, 2401, 2137, 2385, 3145, 5114959388424407518058540, 2833, 2833, 2849, 2849, 2833, 2833, 250, 67]
private theorem r125_0 : insertionInterval 8 (reps8[125]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat125_0 (by decide +kernel)
private def dat125_32 : Array Nat := #[2137, 2705, 2153, 2721, 2137, 2705, 3145, 378, 2201, 2705, 2217, 2721, 2201, 2705, 3209, 67, 2137, 378, 2153, 378, 2137, 378, 3145, 67, 250, 250, 250, 67, 250, 67, 67, 67]
private theorem r125_32 : insertionInterval 8 (reps8[125]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat125_32 (by decide +kernel)
private def dat125_64 : Array Nat := #[2137, 2385, 2153, 2401, 2137, 2385, 3145, 698, 2201, 634, 2217, 634, 2201, 634, 3209, 67, 2137, 2385, 2153, 2401, 2137, 2385, 3145, 67, 250, 250, 250, 67, 250, 67, 67, 67]
private theorem r125_64 : insertionInterval 8 (reps8[125]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat125_64 (by decide +kernel)
private def dat125_96 : Array Nat := #[2137, 378, 2153, 378, 2137, 378, 3145, 67, 2201, 378, 2217, 67, 2201, 67, 67, 67, 2137, 378, 2153, 67, 2137, 67, 67, 67, 250, 67, 67, 67, 67, 67, 67, 67]
private theorem r125_96 : insertionInterval 8 (reps8[125]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat125_96 (by decide +kernel)
private def dat125_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r125_128 : insertionInterval 8 (reps8[125]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat125_128 (by decide +kernel)
private def dat125_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r125_160 : insertionInterval 8 (reps8[125]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat125_160 (by decide +kernel)
private def dat125_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r125_192 : insertionInterval 8 (reps8[125]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat125_192 (by decide +kernel)
private def dat125_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r125_224 : insertionInterval 8 (reps8[125]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat125_224 (by decide +kernel)
private theorem p125 : familyInterval 8 reps8 reps9 125 126 := singleton_family (join_interval (join_interval (join_interval r125_0 r125_32) (join_interval r125_64 r125_96)) (join_interval (join_interval r125_128 r125_160) (join_interval r125_192 r125_224)))
theorem residual_extension_8_125 : familyInterval 8 reps8 reps9 125 126 := p125
#print axioms residual_extension_8_125
end Erdos151.Order67.ResidualAtlas
