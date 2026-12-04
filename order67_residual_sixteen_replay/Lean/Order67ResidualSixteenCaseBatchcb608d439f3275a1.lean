import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootPairTables
import Order67ResidualSixteenOrbit

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS211N40CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ]

private def Order67ResidualSixteenS211N40CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 4, 3, 6, 5],
  ![0, 1, 3, 2, 5, 4, 6],
  ![0, 1, 3, 5, 2, 6, 4],
  ![0, 1, 4, 2, 6, 3, 5],
  ![0, 1, 4, 6, 2, 5, 3],
  ![0, 1, 5, 3, 6, 2, 4],
  ![0, 1, 5, 6, 3, 4, 2],
  ![0, 1, 6, 4, 5, 2, 3],
  ![0, 1, 6, 5, 4, 3, 2],
  ![1, 0, 2, 3, 4, 5, 6],
  ![1, 0, 2, 4, 3, 6, 5],
  ![1, 0, 3, 2, 5, 4, 6],
  ![1, 0, 3, 5, 2, 6, 4],
  ![1, 0, 4, 2, 6, 3, 5],
  ![1, 0, 4, 6, 2, 5, 3],
  ![1, 0, 5, 3, 6, 2, 4],
  ![1, 0, 5, 6, 3, 4, 2],
  ![1, 0, 6, 4, 5, 2, 3],
  ![1, 0, 6, 5, 4, 3, 2]]

private theorem Order67ResidualSixteenS211N40CachedValidperms :
    Order67ResidualSixteenS211N40CachedPerms.all (residualRootNeighborPermCheck #[2, 1, 24, 36, 68, 72, 48]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N40CachedCover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[2, 1, 24, 36, 68, 72, 48] Order67ResidualSixteenS211N40CachedPerms Order67ResidualSixteenS211N40CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N40CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[2, 1, 24, 36, 68, 72, 48] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 Order67ResidualSixteenS211N40CachedWitnesses = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS211N40CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true]

theorem Order67ResidualSixteenS211N40CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[2, 1, 24, 36, 68, 72, 48] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 Order67ResidualSixteenS211N40CachedPerms Order67ResidualSixteenS211N40CachedWitnesses Order67ResidualSixteenS211N40CachedValidperms Order67ResidualSixteenS211N40CachedCover Order67ResidualSixteenS211N40CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS243N40CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ]

private def Order67ResidualSixteenS243N40CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 4, 3, 6, 5],
  ![0, 1, 3, 2, 5, 4, 6],
  ![0, 1, 3, 5, 2, 6, 4],
  ![0, 1, 4, 2, 6, 3, 5],
  ![0, 1, 4, 6, 2, 5, 3],
  ![0, 1, 5, 3, 6, 2, 4],
  ![0, 1, 5, 6, 3, 4, 2],
  ![0, 1, 6, 4, 5, 2, 3],
  ![0, 1, 6, 5, 4, 3, 2],
  ![1, 0, 2, 3, 4, 5, 6],
  ![1, 0, 2, 4, 3, 6, 5],
  ![1, 0, 3, 2, 5, 4, 6],
  ![1, 0, 3, 5, 2, 6, 4],
  ![1, 0, 4, 2, 6, 3, 5],
  ![1, 0, 4, 6, 2, 5, 3],
  ![1, 0, 5, 3, 6, 2, 4],
  ![1, 0, 5, 6, 3, 4, 2],
  ![1, 0, 6, 4, 5, 2, 3],
  ![1, 0, 6, 5, 4, 3, 2]]

private theorem Order67ResidualSixteenS243N40CachedValidperms :
    Order67ResidualSixteenS243N40CachedPerms.all (residualRootNeighborPermCheck #[2, 1, 24, 36, 68, 72, 48]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N40CachedCover :
    residualSixteenOrbitWidthsCovered #[18, 33, 72, 132, 193, 194, 52, 56] #[2, 1, 24, 36, 68, 72, 48] Order67ResidualSixteenS243N40CachedPerms Order67ResidualSixteenS243N40CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N40CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[2, 1, 24, 36, 68, 72, 48] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 Order67ResidualSixteenS243N40CachedWitnesses = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS243N40CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true]

theorem Order67ResidualSixteenS243N40CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[18, 33, 72, 132, 193, 194, 52, 56] #[2, 1, 24, 36, 68, 72, 48] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_243 residual_root_width_options_243 Order67ResidualSixteenS243N40CachedPerms Order67ResidualSixteenS243N40CachedWitnesses Order67ResidualSixteenS243N40CachedValidperms Order67ResidualSixteenS243N40CachedCover Order67ResidualSixteenS243N40CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS243N46CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ]

private def Order67ResidualSixteenS243N46CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 3, 2, 5, 4, 6]]

private theorem Order67ResidualSixteenS243N46CachedValidperms :
    Order67ResidualSixteenS243N46CachedPerms.all (residualRootNeighborPermCheck #[2, 65, 24, 36, 68, 72, 50]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N46CachedCover :
    residualSixteenOrbitWidthsCovered #[18, 33, 72, 132, 193, 194, 52, 56] #[2, 65, 24, 36, 68, 72, 50] Order67ResidualSixteenS243N46CachedPerms Order67ResidualSixteenS243N46CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS243N46CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[2, 65, 24, 36, 68, 72, 50] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 Order67ResidualSixteenS243N46CachedWitnesses = true := by
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS243N46CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true]

theorem Order67ResidualSixteenS243N46CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[18, 33, 72, 132, 193, 194, 52, 56] #[2, 65, 24, 36, 68, 72, 50] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_243 residual_root_width_options_243 Order67ResidualSixteenS243N46CachedPerms Order67ResidualSixteenS243N46CachedWitnesses Order67ResidualSixteenS243N46CachedValidperms Order67ResidualSixteenS243N46CachedCover Order67ResidualSixteenS243N46CachedChecked

end Erdos151.Order67
