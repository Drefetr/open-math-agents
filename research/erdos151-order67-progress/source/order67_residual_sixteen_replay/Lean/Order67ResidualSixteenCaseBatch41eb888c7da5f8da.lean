import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootPairTables
import Order67ResidualSixteenNumericBatchc3eb505db136326a
import Order67ResidualSixteenOrbit
import Order67ResidualSixteenS211N55CachedCheck0
import Order67ResidualSixteenS243N63CachedCheck3

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS243N55CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ]

private def Order67ResidualSixteenS243N55CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 4, 3, 6, 5],
  ![1, 0, 3, 2, 5, 4, 6],
  ![1, 3, 0, 5, 2, 6, 4],
  ![2, 0, 4, 1, 6, 3, 5],
  ![2, 4, 0, 6, 1, 5, 3],
  ![3, 1, 5, 0, 6, 2, 4],
  ![3, 5, 1, 6, 0, 4, 2],
  ![4, 2, 6, 0, 5, 1, 3],
  ![4, 6, 2, 5, 0, 3, 1],
  ![5, 3, 6, 1, 4, 0, 2],
  ![5, 6, 3, 4, 1, 2, 0],
  ![6, 4, 5, 2, 3, 0, 1],
  ![6, 5, 4, 3, 2, 1, 0]]

private theorem Order67ResidualSixteenS243N55CachedValidperms :
    Order67ResidualSixteenS243N55CachedPerms.all (residualRootNeighborPermCheck #[6, 9, 17, 34, 68, 72, 48]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N55CachedCover :
    residualSixteenOrbitWidthsCovered #[18, 33, 72, 132, 193, 194, 52, 56] #[6, 9, 17, 34, 68, 72, 48] Order67ResidualSixteenS243N55CachedPerms Order67ResidualSixteenS243N55CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N55CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 9, 17, 34, 68, 72, 48] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 Order67ResidualSixteenS243N55CachedWitnesses = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS243N55CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true]

theorem Order67ResidualSixteenS243N55CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[18, 33, 72, 132, 193, 194, 52, 56] #[6, 9, 17, 34, 68, 72, 48] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_243 residual_root_width_options_243 Order67ResidualSixteenS243N55CachedPerms Order67ResidualSixteenS243N55CachedWitnesses Order67ResidualSixteenS243N55CachedValidperms Order67ResidualSixteenS243N55CachedCover Order67ResidualSixteenS243N55CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS243N63CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 5, 4, 0, 3, 0, 0], [1, 0, 2, 4], []),
  ([4, 4, 5, 3, 3, 0, 0], [2, 0, 1, 3, 4], []),
  ([4, 4, 4, 3, 3, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([4, 4, 4, 4, 3, 3, 0], [0, 1, 2, 3, 4, 5], [])]

private def Order67ResidualSixteenS243N63CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 6, 5],
  ![1, 0, 2, 4, 3, 5, 6],
  ![1, 0, 2, 4, 3, 6, 5]]

private theorem Order67ResidualSixteenS243N63CachedValidperms :
    Order67ResidualSixteenS243N63CachedPerms.all (residualRootNeighborPermCheck #[10, 17, 96, 97, 98, 28, 28]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N63CachedCover :
    residualSixteenOrbitWidthsCovered #[18, 33, 72, 132, 193, 194, 52, 56] #[10, 17, 96, 97, 98, 28, 28] Order67ResidualSixteenS243N63CachedPerms Order67ResidualSixteenS243N63CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N63CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 Order67ResidualSixteenS243N63CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS243N63CachedCheck0
  have h1 := Order67ResidualSixteenS243N63CachedCheck1
  have h2 := Order67ResidualSixteenS243N63CachedCheck2
  have h3 := Order67ResidualSixteenS243N63CachedCheck3
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS243N63CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 ⊢
  simp only [h0, h1, h2, h3, Bool.true_and]

theorem Order67ResidualSixteenS243N63CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[18, 33, 72, 132, 193, 194, 52, 56] #[10, 17, 96, 97, 98, 28, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_243 residual_root_width_options_243 Order67ResidualSixteenS243N63CachedPerms Order67ResidualSixteenS243N63CachedWitnesses Order67ResidualSixteenS243N63CachedValidperms Order67ResidualSixteenS243N63CachedCover Order67ResidualSixteenS243N63CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS211N55CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 4, 4, 4, 4, 4, 4], [0, 1, 2, 3, 4, 5, 6], [])]

private def Order67ResidualSixteenS211N55CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 4, 3, 6, 5],
  ![1, 0, 3, 2, 5, 4, 6],
  ![1, 3, 0, 5, 2, 6, 4],
  ![2, 0, 4, 1, 6, 3, 5],
  ![2, 4, 0, 6, 1, 5, 3],
  ![3, 1, 5, 0, 6, 2, 4],
  ![3, 5, 1, 6, 0, 4, 2],
  ![4, 2, 6, 0, 5, 1, 3],
  ![4, 6, 2, 5, 0, 3, 1],
  ![5, 3, 6, 1, 4, 0, 2],
  ![5, 6, 3, 4, 1, 2, 0],
  ![6, 4, 5, 2, 3, 0, 1],
  ![6, 5, 4, 3, 2, 1, 0]]

private theorem Order67ResidualSixteenS211N55CachedValidperms :
    Order67ResidualSixteenS211N55CachedPerms.all (residualRootNeighborPermCheck #[6, 9, 17, 34, 68, 72, 48]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N55CachedCover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[6, 9, 17, 34, 68, 72, 48] Order67ResidualSixteenS211N55CachedPerms Order67ResidualSixteenS211N55CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N55CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 9, 17, 34, 68, 72, 48] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 Order67ResidualSixteenS211N55CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS211N55CachedCheck0
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS211N55CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 ⊢
  simp only [h0]

theorem Order67ResidualSixteenS211N55CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[6, 9, 17, 34, 68, 72, 48] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 Order67ResidualSixteenS211N55CachedPerms Order67ResidualSixteenS211N55CachedWitnesses Order67ResidualSixteenS211N55CachedValidperms Order67ResidualSixteenS211N55CachedCover Order67ResidualSixteenS211N55CachedChecked

end Erdos151.Order67
