import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat94_0 : Array Nat := #[1081, 1394, 1673, 1954, 1113, 1986, 1673, 1986, 1081, 1954, 1673, 1954, 1673, 1954, 1673, 1954, 1081, 1394, 1146, 698, 1113, 1394, 1146, 698, 1081, 1394, 1146, 698, 1248, 1248, 1248, 59]
private theorem r94_0 : insertionInterval 7 (reps7[94]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat94_0 (by decide +kernel)
private def dat94_32 : Array Nat := #[1081, 378, 1673, 378, 1113, 378, 1673, 378, 1081, 378, 1673, 378, 1673, 378, 1673, 59, 1081, 378, 1146, 378, 1113, 378, 1146, 59, 1081, 378, 1146, 59, 1248, 59, 59, 59]
private theorem r94_32 : insertionInterval 7 (reps7[94]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat94_32 (by decide +kernel)
private def dat94_64 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r94_64 : insertionInterval 7 (reps7[94]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat94_64 (by decide +kernel)
private def dat94_96 : Array Nat := #[51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51, 51]
private theorem r94_96 : insertionInterval 7 (reps7[94]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat94_96 (by decide +kernel)
private theorem p94 : familyInterval 7 reps7 reps8 94 95 := singleton_family (join_interval (join_interval r94_0 r94_32) (join_interval r94_64 r94_96))
theorem residual_extension_7_94 : familyInterval 7 reps7 reps8 94 95 := p94
#print axioms residual_extension_7_94
end Erdos151.Order67.ResidualAtlas
