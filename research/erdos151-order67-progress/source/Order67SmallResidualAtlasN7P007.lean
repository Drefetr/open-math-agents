import Order67SmallResidualAtlasData
namespace Erdos151.Order67.ResidualAtlas
set_option maxRecDepth 64000
set_option maxHeartbeats 0
private def dat7_0 : Array Nat := #[1081, 14943664342119933841476, 1321, 14353481905147504427660, 1113, 5656341982717977039740, 5620067730720938427132, 5813757701784377787500, 1081, 8017489195355812139620, 1321, 8036045567331584770652, 1177, 7437181384870933302164, 1450, 16993093019127538844636, 1081, 10378095976038708810340, 1321, 10396652348014481441372, 1113, 9798362374506571369364, 1386, 17140666830980356047836, 1081, 9947015071696038167428, 1321, 17149754954288785359908, 1248, 1248, 1248, 59]
private theorem r7_0 : insertionInterval 7 (reps7[7]?.getD #[]) reps8 0 32 :=
  interval_of_certificate 7 _ _ 0 dat7_0 (by decide +kernel)
private def dat7_32 : Array Nat := #[1081, 12712221590916174450900, 378, 378, 1113, 12160590451610605324588, 378, 378, 1081, 12308094598405955259172, 378, 378, 1177, 12859335193826880392012, 378, 59, 1081, 12455666299196321303332, 378, 378, 1113, 12859909402779621788492, 378, 59, 1081, 1472, 1472, 59, 1248, 59, 59, 59]
private theorem r7_32 : insertionInterval 7 (reps7[7]?.getD #[]) reps8 32 64 :=
  interval_of_certificate 7 _ _ 32 dat7_32 (by decide +kernel)
private def dat7_64 : Array Nat := #[1081, 1146, 1321, 1146, 1113, 1146, 1146, 634, 1081, 1210, 1321, 1210, 1177, 1210, 1210, 59, 1081, 1146, 1321, 1146, 1113, 1146, 1146, 59, 1081, 1146, 1321, 59, 1248, 59, 59, 59]
private theorem r7_64 : insertionInterval 7 (reps7[7]?.getD #[]) reps8 64 96 :=
  interval_of_certificate 7 _ _ 64 dat7_64 (by decide +kernel)
private def dat7_96 : Array Nat := #[1081, 1146, 378, 378, 1113, 1146, 378, 59, 1081, 1146, 378, 59, 1177, 59, 59, 59, 1081, 1146, 378, 59, 1113, 59, 59, 59, 1081, 59, 59, 59, 59, 59, 59, 59]
private theorem r7_96 : insertionInterval 7 (reps7[7]?.getD #[]) reps8 96 128 :=
  interval_of_certificate 7 _ _ 96 dat7_96 (by decide +kernel)
private theorem p7 : familyInterval 7 reps7 reps8 7 8 := singleton_family (join_interval (join_interval r7_0 r7_32) (join_interval r7_64 r7_96))
theorem residual_extension_7_7 : familyInterval 7 reps7 reps8 7 8 := p7
#print axioms residual_extension_7_7
end Erdos151.Order67.ResidualAtlas
