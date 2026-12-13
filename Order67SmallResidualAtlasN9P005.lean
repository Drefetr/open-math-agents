import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat5_0 : Array Nat := #[4185, 4433, 4201, 4449, 4185, 4433, 5193, 5441, 4249, 4753, 4265, 4769, 4249, 4753, 6281, 6785, 4185, 4433, 4201, 4449, 4185, 4433, 5193, 5441, 7177, 4881, 7177, 4897, 7177, 4881, 7177, 75]
private theorem r5_0 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 0 32 :=
  interval_of_certificate 9 _ _ 0 dat5_0 (by decide +kernel)
private def dat5_32 : Array Nat := #[4185, 4753, 4201, 4769, 4185, 4753, 5193, 6785, 4249, 4753, 4265, 4769, 4249, 4753, 6281, 75, 4185, 378, 4201, 378, 4185, 378, 5193, 75, 7177, 250, 7177, 75, 7177, 75, 75, 75]
private theorem r5_32 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 32 64 :=
  interval_of_certificate 9 _ _ 32 dat5_32 (by decide +kernel)
private def dat5_64 : Array Nat := #[4185, 4433, 4201, 4449, 4185, 4433, 5193, 5441, 4249, 634, 4265, 634, 4249, 634, 6281, 75, 4185, 4433, 4201, 4449, 4185, 4433, 5193, 75, 7177, 250, 7177, 75, 7177, 75, 75, 75]
private theorem r5_64 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 64 96 :=
  interval_of_certificate 9 _ _ 64 dat5_64 (by decide +kernel)
private def dat5_96 : Array Nat := #[4185, 378, 4201, 378, 4185, 378, 5193, 75, 4249, 378, 4265, 75, 4249, 75, 75, 75, 4185, 378, 4201, 75, 4185, 75, 75, 75, 7177, 75, 75, 75, 75, 75, 75, 75]
private theorem r5_96 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 96 128 :=
  interval_of_certificate 9 _ _ 96 dat5_96 (by decide +kernel)
private def dat5_128 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r5_128 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 128 160 :=
  interval_of_certificate 9 _ _ 128 dat5_128 (by decide +kernel)
private def dat5_160 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r5_160 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 160 192 :=
  interval_of_certificate 9 _ _ 160 dat5_160 (by decide +kernel)
private def dat5_192 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r5_192 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 192 224 :=
  interval_of_certificate 9 _ _ 192 dat5_192 (by decide +kernel)
private def dat5_224 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r5_224 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 224 256 :=
  interval_of_certificate 9 _ _ 224 dat5_224 (by decide +kernel)
private def dat5_256 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r5_256 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 256 288 :=
  interval_of_certificate 9 _ _ 256 dat5_256 (by decide +kernel)
private def dat5_288 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r5_288 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 288 320 :=
  interval_of_certificate 9 _ _ 288 dat5_288 (by decide +kernel)
private def dat5_320 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r5_320 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 320 352 :=
  interval_of_certificate 9 _ _ 320 dat5_320 (by decide +kernel)
private def dat5_352 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r5_352 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 352 384 :=
  interval_of_certificate 9 _ _ 352 dat5_352 (by decide +kernel)
private def dat5_384 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r5_384 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 384 416 :=
  interval_of_certificate 9 _ _ 384 dat5_384 (by decide +kernel)
private def dat5_416 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r5_416 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 416 448 :=
  interval_of_certificate 9 _ _ 416 dat5_416 (by decide +kernel)
private def dat5_448 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r5_448 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 448 480 :=
  interval_of_certificate 9 _ _ 448 dat5_448 (by decide +kernel)
private def dat5_480 : Array Nat := #[59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59, 59]
private theorem r5_480 : insertionInterval 9 (reps9[5]?.getD #[]) reps10 480 512 :=
  interval_of_certificate 9 _ _ 480 dat5_480 (by decide +kernel)
private theorem p5 : familyInterval 9 reps9 reps10 5 6 := singleton_family (join_interval (join_interval (join_interval (join_interval r5_0 r5_32) (join_interval r5_64 r5_96)) (join_interval (join_interval r5_128 r5_160) (join_interval r5_192 r5_224))) (join_interval (join_interval (join_interval r5_256 r5_288) (join_interval r5_320 r5_352)) (join_interval (join_interval r5_384 r5_416) (join_interval r5_448 r5_480))))
theorem residual_extension_9_5 : familyInterval 9 reps9 reps10 5 6 := p5
#print axioms residual_extension_9_5
end Erdos151.Order67.ResidualAtlas
