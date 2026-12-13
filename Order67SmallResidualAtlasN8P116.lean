import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat116_0 : Array Nat := #[2201, 2385, 2217, 2657, 2201, 2385, 2825, 2881, 2201, 3217, 2217, 3233, 2201, 3217, 2825, 5115099467965006823325708, 2329, 2385, 2601, 2657, 2329, 2385, 2825, 2881, 2329, 2656406919855181815884004, 2601, 2723186405635523961102492, 2329, 2725695126660110592516252, 2825, 67]
private theorem r116_0 : insertionInterval 8 (reps8[116]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat116_0 (by decide +kernel)
private def dat116_32 : Array Nat := #[2201, 3153, 2217, 2657, 2201, 3153, 3296434541860702413029604, 3325149239077323930218652, 2201, 3217, 2217, 3233, 2201, 3217, 3332675402152442820427932, 67, 2601, 3153, 2601, 2657, 3153, 3153, 442, 67, 2601, 474, 2601, 67, 5035132832404312249368780, 67, 67, 67]
private theorem r116_32 : insertionInterval 8 (reps8[116]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat116_32 (by decide +kernel)
private def dat116_64 : Array Nat := #[2201, 2385, 2217, 3169, 2201, 2385, 3901044413131250628919524, 3929620793544284317986972, 2201, 3217, 2217, 3233, 2201, 3217, 3937146956619403208196252, 67, 2329, 2385, 3169, 3169, 2329, 2385, 698, 67, 2329, 746, 5072902507118331987296460, 67, 2329, 67, 67, 67]
private theorem r116_64 : insertionInterval 8 (reps8[116]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat116_64 (by decide +kernel)
private def dat116_96 : Array Nat := #[2201, 3153, 2217, 3169, 2201, 3153, 826, 67, 2201, 3217, 2217, 67, 2201, 67, 67, 67, 3153, 3153, 3169, 67, 3153, 67, 67, 67, 3835183659605997600669828, 67, 67, 67, 67, 67, 67, 67]
private theorem r116_96 : insertionInterval 8 (reps8[116]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat116_96 (by decide +kernel)
private def dat116_128 : Array Nat := #[2201, 2385, 2217, 2657, 2201, 2385, 2825, 2881, 2201, 4470236533669544386369764, 2217, 4536601069038670069303452, 2201, 4539109790063256700717212, 2825, 67, 2329, 2385, 2601, 2657, 2329, 2385, 2825, 67, 2329, 1242, 2601, 67, 2329, 67, 67, 67]
private theorem r116_128 : insertionInterval 8 (reps8[116]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat116_128 (by decide +kernel)
private def dat116_160 : Array Nat := #[2201, 2657, 2217, 2657, 2201, 5112885214802120222970060, 1394, 67, 2201, 1370, 2217, 67, 2201, 67, 67, 67, 2601, 2657, 2601, 67, 4402005445590463176247428, 67, 67, 67, 2601, 67, 67, 67, 67, 67, 67, 67]
private theorem r116_160 : insertionInterval 8 (reps8[116]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat116_160 (by decide +kernel)
private def dat116_192 : Array Nat := #[2201, 2385, 2217, 5115098247770982764875980, 2201, 2385, 1650, 67, 2201, 1642, 2217, 67, 2201, 67, 67, 67, 2329, 2385, 4402143219851065605359748, 67, 2329, 67, 67, 67, 2329, 67, 67, 67, 67, 67, 67, 67]
private theorem r116_192 : insertionInterval 8 (reps8[116]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat116_192 (by decide +kernel)
private def dat116_224 : Array Nat := #[2201, 3835596982388710830022788, 2217, 67, 2201, 67, 67, 67, 2201, 67, 67, 67, 67, 67, 67, 67, 4470385762554260019511508, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r116_224 : insertionInterval 8 (reps8[116]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat116_224 (by decide +kernel)
private theorem p116 : familyInterval 8 reps8 reps9 116 117 := singleton_family (join_interval (join_interval (join_interval r116_0 r116_32) (join_interval r116_64 r116_96)) (join_interval (join_interval r116_128 r116_160) (join_interval r116_192 r116_224)))
theorem residual_extension_8_116 : familyInterval 8 reps8 reps9 116 117 := p116
#print axioms residual_extension_8_116
end Erdos151.Order67.ResidualAtlas
