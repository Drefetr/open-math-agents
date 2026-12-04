import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootPairTables
import Order67ResidualSixteenNumericBatch0f63e29659383872
import Order67ResidualSixteenNumericBatch2894aac69fed8cfc
import Order67ResidualSixteenNumericBatch59bb2df418278bec
import Order67ResidualSixteenNumericBatch78ccb40a091cdb67
import Order67ResidualSixteenNumericBatchabbde83a5282eb5e
import Order67ResidualSixteenOrbit
import Order67ResidualSixteenS243N76CachedCheck3

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS211N70CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([6, 0, 0, 0, 0, 0, 0], [0], []),
  ([5, 4, 5, 4, 0, 3, 3], [0, 2, 1, 3, 5, 6], []),
  ([5, 4, 4, 4, 3, 4, 3], [0, 1, 2, 3, 5, 4, 6], []),
  ([5, 4, 4, 5, 3, 3, 3], [0, 3, 1, 2, 4, 5, 6], []),
  ([5, 4, 4, 4, 3, 3, 3], [0, 1, 2, 3, 4, 5, 6], []),
  ([5, 4, 4, 4, 4, 3, 3], [0, 1, 2, 3, 4, 5, 6], [])]

private def Order67ResidualSixteenS211N70CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 3, 4, 6, 5]]

private theorem Order67ResidualSixteenS211N70CachedValidperms :
    Order67ResidualSixteenS211N70CachedPerms.all (residualRootNeighborPermCheck #[16, 36, 66, 96, 97, 26, 28]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N70CachedCover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[16, 36, 66, 96, 97, 26, 28] Order67ResidualSixteenS211N70CachedPerms Order67ResidualSixteenS211N70CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N70CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[16, 36, 66, 96, 97, 26, 28] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 Order67ResidualSixteenS211N70CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS211N70CachedCheck0
  have h1 := Order67ResidualSixteenS211N70CachedCheck1
  have h2 := Order67ResidualSixteenS211N70CachedCheck2
  have h3 := Order67ResidualSixteenS211N70CachedCheck3
  have h4 := Order67ResidualSixteenS211N70CachedCheck4
  have h5 := Order67ResidualSixteenS211N70CachedCheck5
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS211N70CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 ⊢
  simp only [h0, h1, h2, h3, h4, h5, Bool.true_and]

theorem Order67ResidualSixteenS211N70CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[16, 36, 66, 96, 97, 26, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 Order67ResidualSixteenS211N70CachedPerms Order67ResidualSixteenS211N70CachedWitnesses Order67ResidualSixteenS211N70CachedValidperms Order67ResidualSixteenS211N70CachedCover Order67ResidualSixteenS211N70CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS215N46CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([6, 0, 0, 0, 0, 0, 0], [0], []),
  ([5, 4, 4, 5, 0, 4, 0], [0, 3, 1, 2, 5], []),
  ([5, 4, 4, 4, 4, 5, 0], [0, 5, 1, 2, 3, 4], []),
  ([5, 5, 4, 4, 4, 4, 0], [0, 1, 2, 3, 4, 5], []),
  ([5, 4, 4, 4, 4, 4, 0], [0, 1, 2, 3, 4, 5], [])]

private def Order67ResidualSixteenS215N46CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 3, 2, 5, 4, 6]]

private theorem Order67ResidualSixteenS215N46CachedValidperms :
    Order67ResidualSixteenS215N46CachedPerms.all (residualRootNeighborPermCheck #[2, 65, 24, 36, 68, 72, 50]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N46CachedCover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[2, 65, 24, 36, 68, 72, 50] Order67ResidualSixteenS215N46CachedPerms Order67ResidualSixteenS215N46CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N46CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[2, 65, 24, 36, 68, 72, 50] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 Order67ResidualSixteenS215N46CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS215N46CachedCheck0
  have h1 := Order67ResidualSixteenS215N46CachedCheck1
  have h2 := Order67ResidualSixteenS215N46CachedCheck2
  have h3 := Order67ResidualSixteenS215N46CachedCheck3
  have h4 := Order67ResidualSixteenS215N46CachedCheck4
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS215N46CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 ⊢
  simp only [h0, h1, h2, h3, h4, Bool.true_and]

theorem Order67ResidualSixteenS215N46CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[2, 65, 24, 36, 68, 72, 50] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 Order67ResidualSixteenS215N46CachedPerms Order67ResidualSixteenS215N46CachedWitnesses Order67ResidualSixteenS215N46CachedValidperms Order67ResidualSixteenS215N46CachedCover Order67ResidualSixteenS215N46CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS243N76CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 4, 5, 3, 0, 3, 0], [2, 0, 1, 3, 5], []),
  ([5, 0, 4, 3, 0, 3, 0], [0, 2, 3, 5], []),
  ([4, 4, 4, 3, 3, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([4, 4, 4, 4, 3, 3, 0], [0, 1, 2, 3, 4, 5], [])]

private def Order67ResidualSixteenS243N76CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 4, 3, 6, 5]]

private theorem Order67ResidualSixteenS243N76CachedValidperms :
    Order67ResidualSixteenS243N76CachedPerms.all (residualRootNeighborPermCheck #[24, 40, 80, 67, 37, 82, 44]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N76CachedCover :
    residualSixteenOrbitWidthsCovered #[18, 33, 72, 132, 193, 194, 52, 56] #[24, 40, 80, 67, 37, 82, 44] Order67ResidualSixteenS243N76CachedPerms Order67ResidualSixteenS243N76CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N76CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 Order67ResidualSixteenS243N76CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS243N76CachedCheck0
  have h1 := Order67ResidualSixteenS243N76CachedCheck1
  have h2 := Order67ResidualSixteenS243N76CachedCheck2
  have h3 := Order67ResidualSixteenS243N76CachedCheck3
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS243N76CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 ⊢
  simp only [h0, h1, h2, h3, Bool.true_and]

theorem Order67ResidualSixteenS243N76CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[18, 33, 72, 132, 193, 194, 52, 56] #[24, 40, 80, 67, 37, 82, 44] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_243 residual_root_width_options_243 Order67ResidualSixteenS243N76CachedPerms Order67ResidualSixteenS243N76CachedWitnesses Order67ResidualSixteenS243N76CachedValidperms Order67ResidualSixteenS243N76CachedCover Order67ResidualSixteenS243N76CachedChecked

end Erdos151.Order67
