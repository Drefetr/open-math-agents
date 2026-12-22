import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat144_0 : Array Nat := #[2137, 3153, 2153, 3169, 2137, 3153, 2825, 250, 2201, 4470204177408488230650068, 2217, 4434786395009936473522396, 2201, 4470204177408488230650076, 2825, 250, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r144_0 : insertionInterval 8 (reps8[144]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat144_0 (by decide +kernel)
private def dat144_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r144_32 : insertionInterval 8 (reps8[144]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat144_32 (by decide +kernel)
private def dat144_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r144_64 : insertionInterval 8 (reps8[144]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat144_64 (by decide +kernel)
private def dat144_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r144_96 : insertionInterval 8 (reps8[144]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat144_96 (by decide +kernel)
private def dat144_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r144_128 : insertionInterval 8 (reps8[144]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat144_128 (by decide +kernel)
private def dat144_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r144_160 : insertionInterval 8 (reps8[144]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat144_160 (by decide +kernel)
private def dat144_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r144_192 : insertionInterval 8 (reps8[144]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat144_192 (by decide +kernel)
private def dat144_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r144_224 : insertionInterval 8 (reps8[144]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat144_224 (by decide +kernel)
private theorem p144 : familyInterval 8 reps8 reps9 144 145 := singleton_family (join_interval (join_interval (join_interval r144_0 r144_32) (join_interval r144_64 r144_96)) (join_interval (join_interval r144_128 r144_160) (join_interval r144_192 r144_224)))
theorem residual_extension_8_144 : familyInterval 8 reps8 reps9 144 145 := p144
#print axioms residual_extension_8_144
end Erdos151.Order67.ResidualAtlas
