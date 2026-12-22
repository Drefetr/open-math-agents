import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat37_0 : Array Nat := #[2105, 3601, 2217, 2465, 2137, 3601, 2249, 2497, 2105, 3601, 2217, 2465, 2585, 3601, 4465339648039180414058596, 4548103019011252347273268, 2105, 3601, 250, 250, 2137, 3601, 250, 250, 2105, 3601, 250, 250, 2585, 3601, 250, 67]
private theorem r37_0 : insertionInterval 8 (reps8[37]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat37_0 (by decide +kernel)
private def dat37_32 : Array Nat := #[2105, 3601, 2217, 378, 2137, 3601, 2249, 378, 2105, 3601, 2217, 378, 2585, 3601, 2618, 67, 2105, 3601, 250, 250, 2137, 3601, 250, 67, 2105, 3601, 250, 67, 2585, 67, 67, 67]
private theorem r37_32 : insertionInterval 8 (reps8[37]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat37_32 (by decide +kernel)
private def dat37_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r37_64 : insertionInterval 8 (reps8[37]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat37_64 (by decide +kernel)
private def dat37_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r37_96 : insertionInterval 8 (reps8[37]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat37_96 (by decide +kernel)
private def dat37_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r37_128 : insertionInterval 8 (reps8[37]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat37_128 (by decide +kernel)
private def dat37_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r37_160 : insertionInterval 8 (reps8[37]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat37_160 (by decide +kernel)
private def dat37_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r37_192 : insertionInterval 8 (reps8[37]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat37_192 (by decide +kernel)
private def dat37_224 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r37_224 : insertionInterval 8 (reps8[37]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat37_224 (by decide +kernel)
private theorem p37 : familyInterval 8 reps8 reps9 37 38 := singleton_family (join_interval (join_interval (join_interval r37_0 r37_32) (join_interval r37_64 r37_96)) (join_interval (join_interval r37_128 r37_160) (join_interval r37_192 r37_224)))
theorem residual_extension_8_37 : familyInterval 8 reps8 reps9 37 38 := p37
#print axioms residual_extension_8_37
end Erdos151.Order67.ResidualAtlas
