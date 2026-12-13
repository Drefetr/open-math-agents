import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat20_0 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 3153, 2249, 3393, 2105, 2609, 2217, 2721, 3601, 3601, 250, 250, 2105, 2609, 2345, 3393, 2137, 3153, 2377, 3393, 2105, 2609, 2345, 5003839588689910947680412, 3601, 3601, 250, 67]
private theorem r20_0 : insertionInterval 8 (reps8[20]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat20_0 (by decide +kernel)
private def dat20_32 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 3153, 2249, 5039101116586756359622812, 2105, 2609, 2217, 2721, 3601, 3601, 250, 67, 2105, 2609, 2448, 2448, 2137, 3153, 2448, 67, 2105, 2609, 2448, 67, 3601, 67, 67, 67]
private theorem r20_32 : insertionInterval 8 (reps8[20]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat20_32 (by decide +kernel)
private def dat20_64 : Array Nat := #[2105, 3153, 2217, 3393, 2137, 3153, 2249, 3393, 2105, 698, 2217, 698, 250, 250, 250, 67, 2105, 3153, 2345, 3393, 2137, 3153, 2377, 67, 2105, 698, 2345, 67, 250, 67, 67, 67]
private theorem r20_64 : insertionInterval 8 (reps8[20]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat20_64 (by decide +kernel)
private def dat20_96 : Array Nat := #[2105, 3153, 2217, 698, 2137, 3153, 2249, 67, 2105, 698, 2217, 67, 250, 67, 67, 67, 2105, 3153, 2448, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r20_96 : insertionInterval 8 (reps8[20]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat20_96 (by decide +kernel)
private def dat20_128 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 2234, 2249, 1338, 2105, 2609, 2217, 2721, 250, 250, 250, 67, 2105, 2609, 2345, 2362, 2137, 1210, 2377, 67, 2105, 2609, 2345, 67, 250, 67, 67, 67]
private theorem r20_128 : insertionInterval 8 (reps8[20]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat20_128 (by decide +kernel)
private def dat20_160 : Array Nat := #[2105, 2609, 2217, 2721, 2137, 2234, 2249, 67, 2105, 2609, 2217, 67, 250, 67, 67, 67, 2105, 2609, 2448, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r20_160 : insertionInterval 8 (reps8[20]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat20_160 (by decide +kernel)
private def dat20_192 : Array Nat := #[2105, 698, 2217, 698, 2137, 698, 2249, 67, 2105, 698, 2217, 67, 250, 67, 67, 67, 2105, 698, 2345, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67]
private theorem r20_192 : insertionInterval 8 (reps8[20]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat20_192 (by decide +kernel)
private def dat20_224 : Array Nat := #[2105, 698, 2217, 67, 2137, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 2105, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r20_224 : insertionInterval 8 (reps8[20]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat20_224 (by decide +kernel)
private theorem p20 : familyInterval 8 reps8 reps9 20 21 := singleton_family (join_interval (join_interval (join_interval r20_0 r20_32) (join_interval r20_64 r20_96)) (join_interval (join_interval r20_128 r20_160) (join_interval r20_192 r20_224)))
theorem residual_extension_8_20 : familyInterval 8 reps8 reps9 20 21 := p20
#print axioms residual_extension_8_20
end Erdos151.Order67.ResidualAtlas
