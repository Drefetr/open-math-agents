import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat1_0 : Array Nat := #[4249, 4433, 4265, 4705, 4249, 4433, 4873, 4929, 4249, 5265, 4265, 5281, 4249, 5265, 4873, 7297, 4377, 4433, 4649, 4705, 4377, 4433, 4873, 4929, 4377, 6913, 4649, 6913, 4377, 6913, 4873, 75]
private theorem r1_0 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 0 32 :=
  interval_of_certificate 9 _ _ 0 dat1_0 (by decide +kernel)
private def dat1_32 : Array Nat := #[4249, 5201, 4265, 4705, 4249, 5201, 7297, 7297, 4249, 5265, 4265, 5281, 4249, 5265, 7297, 75, 4649, 5201, 4649, 4705, 5201, 5201, 378, 75, 4649, 250, 4649, 75, 250, 75, 75, 75]
private theorem r1_32 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 32 64 :=
  interval_of_certificate 9 _ _ 32 dat1_32 (by decide +kernel)
private def dat1_64 : Array Nat := #[4249, 4433, 4265, 5217, 4249, 4433, 7297, 7297, 4249, 5265, 4265, 5281, 4249, 5265, 7297, 75, 4377, 4433, 5217, 5217, 4377, 4433, 634, 75, 4377, 250, 250, 75, 4377, 75, 75, 75]
private theorem r1_64 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 64 96 :=
  interval_of_certificate 9 _ _ 64 dat1_64 (by decide +kernel)
private def dat1_96 : Array Nat := #[4249, 5201, 4265, 5217, 4249, 5201, 7297, 75, 4249, 5265, 4265, 75, 4249, 75, 75, 75, 5201, 5201, 5217, 75, 5201, 75, 75, 75, 250, 75, 75, 75, 75, 75, 75, 75]
private theorem r1_96 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 96 128 :=
  interval_of_certificate 9 _ _ 96 dat1_96 (by decide +kernel)
private def dat1_128 : Array Nat := #[4249, 4433, 4265, 4705, 4249, 4433, 4873, 4929, 4249, 6913, 4265, 6913, 4249, 6913, 4873, 75, 4377, 4433, 4649, 4705, 4377, 4433, 4873, 75, 4377, 6913, 4649, 75, 4377, 75, 75, 75]
private theorem r1_128 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 128 160 :=
  interval_of_certificate 9 _ _ 128 dat1_128 (by decide +kernel)
private def dat1_160 : Array Nat := #[4249, 4705, 4265, 4705, 4249, 378, 378, 75, 4249, 1146, 4265, 75, 4249, 75, 75, 75, 4649, 4705, 4649, 75, 378, 75, 75, 75, 4649, 75, 75, 75, 75, 75, 75, 75]
private theorem r1_160 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 160 192 :=
  interval_of_certificate 9 _ _ 160 dat1_160 (by decide +kernel)
private def dat1_192 : Array Nat := #[4249, 4433, 4265, 634, 4249, 4433, 634, 75, 4249, 1146, 4265, 75, 4249, 75, 75, 75, 4377, 4433, 634, 75, 4377, 75, 75, 75, 4377, 75, 75, 75, 75, 75, 75, 75]
private theorem r1_192 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 192 224 :=
  interval_of_certificate 9 _ _ 192 dat1_192 (by decide +kernel)
private def dat1_224 : Array Nat := #[4249, 1146, 4265, 75, 4249, 75, 75, 75, 4249, 75, 75, 75, 75, 75, 75, 75, 4218, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75, 75]
private theorem r1_224 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 224 256 :=
  interval_of_certificate 9 _ _ 224 dat1_224 (by decide +kernel)
private def dat1_256 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_256 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 256 288 :=
  interval_of_certificate 9 _ _ 256 dat1_256 (by decide +kernel)
private def dat1_288 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_288 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 288 320 :=
  interval_of_certificate 9 _ _ 288 dat1_288 (by decide +kernel)
private def dat1_320 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_320 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 320 352 :=
  interval_of_certificate 9 _ _ 320 dat1_320 (by decide +kernel)
private def dat1_352 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_352 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 352 384 :=
  interval_of_certificate 9 _ _ 352 dat1_352 (by decide +kernel)
private def dat1_384 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_384 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 384 416 :=
  interval_of_certificate 9 _ _ 384 dat1_384 (by decide +kernel)
private def dat1_416 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_416 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 416 448 :=
  interval_of_certificate 9 _ _ 416 dat1_416 (by decide +kernel)
private def dat1_448 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_448 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 448 480 :=
  interval_of_certificate 9 _ _ 448 dat1_448 (by decide +kernel)
private def dat1_480 : Array Nat := #[67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67]
private theorem r1_480 : insertionInterval 9 (reps9[1]?.getD #[]) reps10 480 512 :=
  interval_of_certificate 9 _ _ 480 dat1_480 (by decide +kernel)
private theorem p1 : familyInterval 9 reps9 reps10 1 2 := singleton_family (join_interval (join_interval (join_interval (join_interval r1_0 r1_32) (join_interval r1_64 r1_96)) (join_interval (join_interval r1_128 r1_160) (join_interval r1_192 r1_224))) (join_interval (join_interval (join_interval r1_256 r1_288) (join_interval r1_320 r1_352)) (join_interval (join_interval r1_384 r1_416) (join_interval r1_448 r1_480))))
theorem residual_extension_9_1 : familyInterval 9 reps9 reps10 1 2 := p1
#print axioms residual_extension_9_1
end Erdos151.Order67.ResidualAtlas
