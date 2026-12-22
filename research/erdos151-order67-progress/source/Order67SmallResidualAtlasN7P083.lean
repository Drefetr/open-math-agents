import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat83_0 : Array Nat := #[1113, 14907387847121321372772, 1129, 12702896896683786017684, 1113, 14923567820980636623652, 378, 378, 1177, 8015259121342001226820, 12719756104296553382972, 12719766396275144133716, 1177, 14934045024400516846548, 378, 378, 1113, 10376404222917982364052, 1129, 10377122645464821404036, 1113, 746, 250, 250, 1370, 14805493995160390341180, 1386, 10397732948044398266948, 1370, 746, 250, 59]
private theorem r83_0 : insertionInterval 7 (reps7[83]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat83_0 (by decide +kernel)
private def dat83_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r83_32 : insertionInterval 7 (reps7[83]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat83_32 (by decide +kernel)
private def dat83_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r83_64 : insertionInterval 7 (reps7[83]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat83_64 (by decide +kernel)
private def dat83_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43]
private theorem r83_96 : insertionInterval 7 (reps7[83]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat83_96 (by decide +kernel)
private theorem p83 : familyInterval 7 reps7 reps8 83 84 := singleton_family (join_interval (join_interval r83_0 r83_32) (join_interval r83_64 r83_96))
theorem residual_extension_7_83 : familyInterval 7 reps7 reps8 83 84 := p83
#print axioms residual_extension_7_83
end Erdos151.Order67.ResidualAtlas
