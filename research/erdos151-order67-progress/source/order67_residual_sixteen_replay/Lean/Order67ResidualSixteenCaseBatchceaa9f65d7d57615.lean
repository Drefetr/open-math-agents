import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootPairTables
import Order67ResidualSixteenNumericBatch0f0638883a1ff979
import Order67ResidualSixteenNumericBatch23ef184d3a1db296
import Order67ResidualSixteenNumericBatchb6d1c06e0422abe4
import Order67ResidualSixteenNumericBatchc3a5844e5c8db20d
import Order67ResidualSixteenNumericBatchea9cb7051b625915
import Order67ResidualSixteenOrbit
import Order67ResidualSixteenS215N56CachedCheck10
import Order67ResidualSixteenS215N56CachedCheck11
import Order67ResidualSixteenS215N56CachedCheck12
import Order67ResidualSixteenS215N56CachedCheck6
import Order67ResidualSixteenS215N56CachedCheck7
import Order67ResidualSixteenS215N56CachedCheck8
import Order67ResidualSixteenS215N56CachedCheck9
import Order67ResidualSixteenS215N70CachedCheck10
import Order67ResidualSixteenS215N70CachedCheck11
import Order67ResidualSixteenS215N70CachedCheck12
import Order67ResidualSixteenS215N70CachedCheck9

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS215N70CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([6, 0, 0, 0, 0, 0, 0], [0], []),
  ([5, 4, 4, 5, 0, 3, 3], [0, 3, 1, 2, 5, 6], []),
  ([5, 4, 5, 5, 3, 0, 0], [0, 2, 3, 1, 4], []),
  ([5, 4, 5, 4, 3, 4, 0], [0, 2, 1, 3, 5, 4], []),
  ([5, 4, 5, 4, 3, 0, 4], [0, 2, 1, 3, 6, 4], []),
  ([5, 5, 4, 4, 4, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([5, 5, 5, 4, 3, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([5, 4, 4, 4, 0, 3, 3], [0, 1, 2, 3, 5, 6], []),
  ([5, 4, 4, 5, 3, 4, 0], [0, 3, 1, 2, 5, 4], []),
  ([5, 4, 5, 4, 3, 3, 0], [0, 2, 1, 3, 4, 5], []),
  ([5, 4, 4, 4, 3, 3, 4], [0, 1, 2, 3, 6, 4, 5], []),
  ([5, 4, 4, 4, 4, 0, 4], [0, 1, 2, 3, 4, 6], []),
  ([5, 4, 4, 4, 3, 4, 4], [0, 1, 2, 3, 5, 6, 4], [])]

private def Order67ResidualSixteenS215N70CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 3, 4, 6, 5]]

private theorem Order67ResidualSixteenS215N70CachedValidperms :
    Order67ResidualSixteenS215N70CachedPerms.all (residualRootNeighborPermCheck #[16, 36, 66, 96, 97, 26, 28]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N70CachedCover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[16, 36, 66, 96, 97, 26, 28] Order67ResidualSixteenS215N70CachedPerms Order67ResidualSixteenS215N70CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N70CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[16, 36, 66, 96, 97, 26, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 Order67ResidualSixteenS215N70CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS215N70CachedCheck0
  have h1 := Order67ResidualSixteenS215N70CachedCheck1
  have h2 := Order67ResidualSixteenS215N70CachedCheck2
  have h3 := Order67ResidualSixteenS215N70CachedCheck3
  have h4 := Order67ResidualSixteenS215N70CachedCheck4
  have h5 := Order67ResidualSixteenS215N70CachedCheck5
  have h6 := Order67ResidualSixteenS215N70CachedCheck6
  have h7 := Order67ResidualSixteenS215N70CachedCheck7
  have h8 := Order67ResidualSixteenS215N70CachedCheck8
  have h9 := Order67ResidualSixteenS215N70CachedCheck9
  have h10 := Order67ResidualSixteenS215N70CachedCheck10
  have h11 := Order67ResidualSixteenS215N70CachedCheck11
  have h12 := Order67ResidualSixteenS215N70CachedCheck12
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS215N70CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.true_and]

theorem Order67ResidualSixteenS215N70CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[16, 36, 66, 96, 97, 26, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 Order67ResidualSixteenS215N70CachedPerms Order67ResidualSixteenS215N70CachedWitnesses Order67ResidualSixteenS215N70CachedValidperms Order67ResidualSixteenS215N70CachedCover Order67ResidualSixteenS215N70CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS215N56CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([0, 0, 3, 3, 3, 0, 0], [2, 3, 4], []),
  ([5, 0, 4, 3, 3, 0, 0], [0, 2, 3, 4], []),
  ([4, 0, 4, 3, 3, 0, 0], [0, 2, 3, 4], []),
  ([5, 3, 4, 0, 0, 3, 4], [0, 2, 6, 1, 5], []),
  ([5, 3, 3, 3, 4, 3, 4], [0, 4, 6, 1, 2, 3, 5], []),
  ([5, 3, 3, 3, 4, 4, 4], [0, 4, 5, 6, 1, 2, 3], []),
  ([4, 4, 3, 3, 4, 3, 4], [0, 1, 4, 6, 2, 3, 5], []),
  ([4, 3, 4, 4, 4, 3, 4], [0, 2, 3, 4, 6, 1, 5], []),
  ([4, 3, 3, 3, 4, 4, 4], [0, 4, 5, 6, 1, 2, 3], []),
  ([4, 3, 3, 3, 4, 3, 0], [0, 4, 1, 2, 3, 5], []),
  ([4, 4, 4, 3, 4, 3, 4], [0, 1, 2, 4, 6, 3, 5], []),
  ([4, 0, 4, 3, 4, 4, 4], [0, 2, 4, 5, 6, 3], []),
  ([4, 3, 3, 4, 4, 4, 4], [0, 3, 4, 5, 6, 1, 2], [])]

private def Order67ResidualSixteenS215N56CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 6, 5],
  ![0, 1, 2, 4, 3, 5, 6],
  ![0, 1, 2, 4, 3, 6, 5],
  ![0, 2, 1, 5, 6, 3, 4],
  ![0, 2, 1, 5, 6, 4, 3],
  ![0, 2, 1, 6, 5, 3, 4],
  ![0, 2, 1, 6, 5, 4, 3]]

private theorem Order67ResidualSixteenS215N56CachedValidperms :
    Order67ResidualSixteenS215N56CachedPerms.all (residualRootNeighborPermCheck #[6, 25, 97, 98, 98, 28, 28]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N56CachedCover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[6, 25, 97, 98, 98, 28, 28] Order67ResidualSixteenS215N56CachedPerms Order67ResidualSixteenS215N56CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N56CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 Order67ResidualSixteenS215N56CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS215N56CachedCheck0
  have h1 := Order67ResidualSixteenS215N56CachedCheck1
  have h2 := Order67ResidualSixteenS215N56CachedCheck2
  have h3 := Order67ResidualSixteenS215N56CachedCheck3
  have h4 := Order67ResidualSixteenS215N56CachedCheck4
  have h5 := Order67ResidualSixteenS215N56CachedCheck5
  have h6 := Order67ResidualSixteenS215N56CachedCheck6
  have h7 := Order67ResidualSixteenS215N56CachedCheck7
  have h8 := Order67ResidualSixteenS215N56CachedCheck8
  have h9 := Order67ResidualSixteenS215N56CachedCheck9
  have h10 := Order67ResidualSixteenS215N56CachedCheck10
  have h11 := Order67ResidualSixteenS215N56CachedCheck11
  have h12 := Order67ResidualSixteenS215N56CachedCheck12
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS215N56CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.true_and]

theorem Order67ResidualSixteenS215N56CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[6, 25, 97, 98, 98, 28, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 Order67ResidualSixteenS215N56CachedPerms Order67ResidualSixteenS215N56CachedWitnesses Order67ResidualSixteenS215N56CachedValidperms Order67ResidualSixteenS215N56CachedCover Order67ResidualSixteenS215N56CachedChecked

end Erdos151.Order67
