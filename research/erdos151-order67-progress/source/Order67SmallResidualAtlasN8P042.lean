import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat42_0 : Array Nat := #[2105, 2225, 2345, 2465, 2137, 3649, 2633, 3649, 2105, 2225, 2345, 2465, 2362, 2482, 4347291880065595354054772, 4477292922061346451849244, 2105, 3649, 2345, 3649, 2137, 3649, 2633, 3649, 2105, 442, 2345, 442, 2362, 250, 4397734380173217919205396, 67]
private theorem r42_0 : insertionInterval 8 (reps8[42]?.getD #[]) reps9 0 32 :=
  interval_of_certificate 8 _ _ 0 dat42_0 (by decide +kernel)
private def dat42_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r42_32 : insertionInterval 8 (reps8[42]?.getD #[]) reps9 32 64 :=
  interval_of_certificate 8 _ _ 32 dat42_32 (by decide +kernel)
private def dat42_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r42_64 : insertionInterval 8 (reps8[42]?.getD #[]) reps9 64 96 :=
  interval_of_certificate 8 _ _ 64 dat42_64 (by decide +kernel)
private def dat42_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r42_96 : insertionInterval 8 (reps8[42]?.getD #[]) reps9 96 128 :=
  interval_of_certificate 8 _ _ 96 dat42_96 (by decide +kernel)
private def dat42_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r42_128 : insertionInterval 8 (reps8[42]?.getD #[]) reps9 128 160 :=
  interval_of_certificate 8 _ _ 128 dat42_128 (by decide +kernel)
private def dat42_160 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r42_160 : insertionInterval 8 (reps8[42]?.getD #[]) reps9 160 192 :=
  interval_of_certificate 8 _ _ 160 dat42_160 (by decide +kernel)
private def dat42_192 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r42_192 : insertionInterval 8 (reps8[42]?.getD #[]) reps9 192 224 :=
  interval_of_certificate 8 _ _ 192 dat42_192 (by decide +kernel)
private def dat42_224 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r42_224 : insertionInterval 8 (reps8[42]?.getD #[]) reps9 224 256 :=
  interval_of_certificate 8 _ _ 224 dat42_224 (by decide +kernel)
private theorem p42 : familyInterval 8 reps8 reps9 42 43 := singleton_family (join_interval (join_interval (join_interval r42_0 r42_32) (join_interval r42_64 r42_96)) (join_interval (join_interval r42_128 r42_160) (join_interval r42_192 r42_224)))
theorem residual_extension_8_42 : familyInterval 8 reps8 reps9 42 43 := p42
#print axioms residual_extension_8_42
end Erdos151.Order67.ResidualAtlas
