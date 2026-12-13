import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat26_0 : Array Nat := #[1081, 933979211249828805756, 3295162311947163241596, 2419556991233421980236, 1113, 4762901615245474214124, 4910473316035337064684, 4872474194142757070940, 1081, 7133272059186717995244, 7280843759976580845804, 7234231503796654778460, 1210, 14943665134318061621500, 14943667377321782345980, 17462261843569226580044, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r26_0 : insertionInterval 7 (reps7[26]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat26_0 (by decide +kernel)
private def dat26_32 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r26_32 : insertionInterval 7 (reps7[26]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat26_32 (by decide +kernel)
private def dat26_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r26_64 : insertionInterval 7 (reps7[26]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat26_64 (by decide +kernel)
private def dat26_96 : Array Nat := #[43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35]
private theorem r26_96 : insertionInterval 7 (reps7[26]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat26_96 (by decide +kernel)
private theorem p26 : familyInterval 7 reps7 reps8 26 27 := singleton_family (join_interval (join_interval r26_0 r26_32) (join_interval r26_64 r26_96))
theorem residual_extension_7_26 : familyInterval 7 reps7 reps8 26 27 := p26
#print axioms residual_extension_7_26
end Erdos151.Order67.ResidualAtlas
