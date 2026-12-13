import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat159_0 : Array Nat := #[1305, 1249, 1129, 1249, 1305, 5655801550762566751180, 1818, 1506, 1305, 8016408331445109527500, 1818, 1506, 1305, 7437080053329695869444, 378, 378, 1305, 1818, 1129, 490, 1305, 1818, 1818, 442, 1305, 1818, 1818, 474, 1305, 1818, 378, 59]
private theorem r159_0 : insertionInterval 7 (reps7[159]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat159_0 (by decide +kernel)
private def dat159_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r159_32 : insertionInterval 7 (reps7[159]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat159_32 (by decide +kernel)
private def dat159_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r159_64 : insertionInterval 7 (reps7[159]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat159_64 (by decide +kernel)
private def dat159_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r159_96 : insertionInterval 7 (reps7[159]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat159_96 (by decide +kernel)
private theorem p159 : familyInterval 7 reps7 reps8 159 160 := singleton_family (join_interval (join_interval r159_0 r159_32) (join_interval r159_64 r159_96))
theorem residual_extension_7_159 : familyInterval 7 reps7 reps8 159 160 := p159
#print axioms residual_extension_7_159
end Erdos151.Order67.ResidualAtlas
