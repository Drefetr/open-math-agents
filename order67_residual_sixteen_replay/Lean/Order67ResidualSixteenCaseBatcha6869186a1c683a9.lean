import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootPairTables
import Order67ResidualSixteenNumericBatch3a2d5132009d593b
import Order67ResidualSixteenNumericBatchacea4cba30d88cc2
import Order67ResidualSixteenNumericBatchd38ae07a536f575c
import Order67ResidualSixteenNumericBatchd978bfbb56c6c15d
import Order67ResidualSixteenNumericBatchf00d5d5bb2d421de
import Order67ResidualSixteenNumericBatchf570c3b9b8464b37
import Order67ResidualSixteenOrbit
import Order67ResidualSixteenS211N76CachedCheck5
import Order67ResidualSixteenS211N76CachedCheck6
import Order67ResidualSixteenS215N88CachedCheck6
import Order67ResidualSixteenS215N88CachedCheck7
import Order67ResidualSixteenS215N88CachedCheck8
import Order67ResidualSixteenS243N56CachedCheck5

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS243N56CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([5, 0, 3, 3, 3, 0, 0], [0, 2, 3, 4], []),
  ([4, 0, 4, 3, 3, 0, 0], [0, 2, 3, 4], []),
  ([4, 3, 3, 3, 3, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([4, 3, 4, 4, 3, 3, 0], [0, 2, 3, 1, 4, 5], []),
  ([4, 3, 3, 4, 3, 3, 4], [0, 3, 6, 1, 2, 4, 5], []),
  ([4, 3, 3, 4, 4, 3, 0], [0, 3, 4, 1, 2, 5], [])]

private def Order67ResidualSixteenS243N56CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 6, 5],
  ![0, 1, 2, 4, 3, 5, 6],
  ![0, 1, 2, 4, 3, 6, 5],
  ![0, 2, 1, 5, 6, 3, 4],
  ![0, 2, 1, 5, 6, 4, 3],
  ![0, 2, 1, 6, 5, 3, 4],
  ![0, 2, 1, 6, 5, 4, 3]]

private theorem Order67ResidualSixteenS243N56CachedValidperms :
    Order67ResidualSixteenS243N56CachedPerms.all (residualRootNeighborPermCheck #[6, 25, 97, 98, 98, 28, 28]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N56CachedCover :
    residualSixteenOrbitWidthsCovered #[18, 33, 72, 132, 193, 194, 52, 56] #[6, 25, 97, 98, 98, 28, 28] Order67ResidualSixteenS243N56CachedPerms Order67ResidualSixteenS243N56CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N56CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 Order67ResidualSixteenS243N56CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS243N56CachedCheck0
  have h1 := Order67ResidualSixteenS243N56CachedCheck1
  have h2 := Order67ResidualSixteenS243N56CachedCheck2
  have h3 := Order67ResidualSixteenS243N56CachedCheck3
  have h4 := Order67ResidualSixteenS243N56CachedCheck4
  have h5 := Order67ResidualSixteenS243N56CachedCheck5
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS243N56CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 ⊢
  simp only [h0, h1, h2, h3, h4, h5, Bool.true_and]

theorem Order67ResidualSixteenS243N56CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[18, 33, 72, 132, 193, 194, 52, 56] #[6, 25, 97, 98, 98, 28, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_243 residual_root_width_options_243 Order67ResidualSixteenS243N56CachedPerms Order67ResidualSixteenS243N56CachedWitnesses Order67ResidualSixteenS243N56CachedValidperms Order67ResidualSixteenS243N56CachedCover Order67ResidualSixteenS243N56CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS211N76CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([5, 0, 4, 3, 0, 3, 0], [0, 2, 3, 5], [(0, 2, 5), (2, 3, 5)]),
  ([4, 0, 4, 3, 0, 3, 0], [0, 2, 3, 5], [(0, 2, 5), (2, 3, 5)]),
  ([4, 4, 5, 3, 4, 3, 3], [2, 0, 1, 4, 3, 5, 6], []),
  ([4, 5, 5, 3, 3, 3, 3], [1, 2, 0, 3, 4, 5, 6], [(0, 1, 2)]),
  ([4, 4, 5, 0, 3, 0, 4], [2, 0, 1, 6, 4], [(0, 1, 2), (0, 1, 6), (1, 4, 6)]),
  ([4, 4, 4, 4, 0, 3, 0], [0, 1, 2, 3, 5], [(0, 1, 2), (0, 2, 5), (2, 3, 5)]),
  ([4, 4, 4, 0, 0, 4, 4], [0, 1, 2, 5, 6], [(0, 1, 2), (0, 1, 6), (0, 2, 5)])]

private def Order67ResidualSixteenS211N76CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 4, 3, 6, 5]]

private theorem Order67ResidualSixteenS211N76CachedValidperms :
    Order67ResidualSixteenS211N76CachedPerms.all (residualRootNeighborPermCheck #[24, 40, 80, 67, 37, 82, 44]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N76CachedCover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[24, 40, 80, 67, 37, 82, 44] Order67ResidualSixteenS211N76CachedPerms Order67ResidualSixteenS211N76CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N76CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 Order67ResidualSixteenS211N76CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS211N76CachedCheck0
  have h1 := Order67ResidualSixteenS211N76CachedCheck1
  have h2 := Order67ResidualSixteenS211N76CachedCheck2
  have h3 := Order67ResidualSixteenS211N76CachedCheck3
  have h4 := Order67ResidualSixteenS211N76CachedCheck4
  have h5 := Order67ResidualSixteenS211N76CachedCheck5
  have h6 := Order67ResidualSixteenS211N76CachedCheck6
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS211N76CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, Bool.true_and]

theorem Order67ResidualSixteenS211N76CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[24, 40, 80, 67, 37, 82, 44] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 Order67ResidualSixteenS211N76CachedPerms Order67ResidualSixteenS211N76CachedWitnesses Order67ResidualSixteenS211N76CachedValidperms Order67ResidualSixteenS211N76CachedCover Order67ResidualSixteenS211N76CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS215N88CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 4, 4, 5, 4, 0, 3], [3, 0, 1, 2, 4, 6], []),
  ([5, 4, 5, 4, 0, 3, 0], [0, 2, 1, 3, 5], []),
  ([4, 4, 5, 4, 5, 3, 0], [2, 4, 0, 1, 3, 5], []),
  ([4, 5, 5, 4, 4, 3, 0], [1, 2, 0, 3, 4, 5], []),
  ([4, 4, 5, 5, 4, 3, 0], [2, 3, 0, 1, 4, 5], []),
  ([4, 4, 5, 4, 4, 4, 0], [2, 0, 1, 3, 4, 5], []),
  ([4, 4, 4, 4, 5, 4, 0], [4, 0, 1, 2, 3, 5], []),
  ([4, 4, 4, 4, 4, 0, 4], [0, 1, 2, 3, 4, 6], []),
  ([4, 4, 4, 4, 0, 3, 3], [0, 1, 2, 3, 5, 6], [])]

private def Order67ResidualSixteenS215N88CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![1, 0, 3, 2, 4, 6, 5],
  ![2, 3, 0, 1, 4, 5, 6],
  ![3, 2, 1, 0, 4, 6, 5]]

private theorem Order67ResidualSixteenS215N88CachedValidperms :
    Order67ResidualSixteenS215N88CachedPerms.all (residualRootNeighborPermCheck #[34, 65, 40, 68, 96, 21, 26]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N88CachedCover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[34, 65, 40, 68, 96, 21, 26] Order67ResidualSixteenS215N88CachedPerms Order67ResidualSixteenS215N88CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N88CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[34, 65, 40, 68, 96, 21, 26] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 Order67ResidualSixteenS215N88CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS215N88CachedCheck0
  have h1 := Order67ResidualSixteenS215N88CachedCheck1
  have h2 := Order67ResidualSixteenS215N88CachedCheck2
  have h3 := Order67ResidualSixteenS215N88CachedCheck3
  have h4 := Order67ResidualSixteenS215N88CachedCheck4
  have h5 := Order67ResidualSixteenS215N88CachedCheck5
  have h6 := Order67ResidualSixteenS215N88CachedCheck6
  have h7 := Order67ResidualSixteenS215N88CachedCheck7
  have h8 := Order67ResidualSixteenS215N88CachedCheck8
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS215N88CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, Bool.true_and]

theorem Order67ResidualSixteenS215N88CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[34, 65, 40, 68, 96, 21, 26] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 Order67ResidualSixteenS215N88CachedPerms Order67ResidualSixteenS215N88CachedWitnesses Order67ResidualSixteenS215N88CachedValidperms Order67ResidualSixteenS215N88CachedCover Order67ResidualSixteenS215N88CachedChecked

end Erdos151.Order67
