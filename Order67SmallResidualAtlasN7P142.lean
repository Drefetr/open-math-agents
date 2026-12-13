import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat142_0 : Array Nat := #[1113, 14907387847121321372860, 1193, 14915931976608403069828, 1113, 14925729548801908677508, 1225, 14970731198531107914388, 1193, 8015257010279675405260, 1193, 8015939544766732178468, 1370, 490, 378, 378, 1113, 10376406333980308186060, 474, 474, 1113, 10377699097421033772068, 442, 442, 9945751730638848330268, 9945693413641621608972, 474, 474, 1370, 490, 250, 59]
private theorem r142_0 : insertionInterval 7 (reps7[142]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat142_0 (by decide +kernel)
private def dat142_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r142_32 : insertionInterval 7 (reps7[142]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat142_32 (by decide +kernel)
private def dat142_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r142_64 : insertionInterval 7 (reps7[142]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat142_64 (by decide +kernel)
private def dat142_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r142_96 : insertionInterval 7 (reps7[142]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat142_96 (by decide +kernel)
private theorem p142 : familyInterval 7 reps7 reps8 142 143 := singleton_family (join_interval (join_interval r142_0 r142_32) (join_interval r142_64 r142_96))
theorem residual_extension_7_142 : familyInterval 7 reps7 reps8 142 143 := p142
#print axioms residual_extension_7_142
end Erdos151.Order67.ResidualAtlas
