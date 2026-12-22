import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootPairTables
import Order67ResidualSixteenNumericBatch0c9cfc49e7c6037a
import Order67ResidualSixteenNumericBatch38f9156aca3f96b0
import Order67ResidualSixteenNumericBatch41c4f95b9fd84840
import Order67ResidualSixteenNumericBatch7483553534af16ca
import Order67ResidualSixteenNumericBatch7cee52cfb35686ce
import Order67ResidualSixteenNumericBatchb3cefeea485d9a2f
import Order67ResidualSixteenNumericBatchb92c9570610758e5
import Order67ResidualSixteenNumericBatche57d05c8d0fbf93b
import Order67ResidualSixteenNumericBatchfd58e5be38180822
import Order67ResidualSixteenOrbit
import Order67ResidualSixteenS211N63CachedCheck10
import Order67ResidualSixteenS211N63CachedCheck5
import Order67ResidualSixteenS211N63CachedCheck6
import Order67ResidualSixteenS211N63CachedCheck7
import Order67ResidualSixteenS211N63CachedCheck8
import Order67ResidualSixteenS211N63CachedCheck9
import Order67ResidualSixteenS215N57CachedCheck10
import Order67ResidualSixteenS215N57CachedCheck11
import Order67ResidualSixteenS215N57CachedCheck9
import Order67ResidualSixteenS215N63CachedCheck12
import Order67ResidualSixteenS215N63CachedCheck9

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS215N57CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([5, 5, 4, 0, 0, 3, 0], [0, 1, 2, 5], []),
  ([4, 0, 4, 5, 4, 3, 0], [3, 0, 2, 4, 5], []),
  ([4, 0, 5, 5, 4, 3, 0], [2, 3, 0, 4, 5], []),
  ([5, 4, 4, 4, 5, 0, 0], [0, 4, 1, 2, 3], []),
  ([4, 4, 5, 4, 4, 3, 0], [2, 0, 1, 3, 4, 5], []),
  ([4, 5, 5, 4, 4, 3, 0], [1, 2, 0, 3, 4, 5], []),
  ([5, 4, 4, 4, 4, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([4, 0, 4, 5, 5, 3, 0], [3, 4, 0, 2, 5], []),
  ([4, 5, 4, 4, 4, 3, 0], [1, 0, 2, 3, 4, 5], []),
  ([4, 4, 4, 4, 5, 0, 4], [4, 0, 1, 2, 3, 6], []),
  ([4, 4, 4, 4, 4, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([4, 4, 4, 4, 4, 0, 4], [0, 1, 2, 3, 4, 6], [])]

private def Order67ResidualSixteenS215N57CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 4, 3, 6, 5]]

private theorem Order67ResidualSixteenS215N57CachedValidperms :
    Order67ResidualSixteenS215N57CachedPerms.all (residualRootNeighborPermCheck #[6, 33, 65, 48, 72, 74, 52]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N57CachedCover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[6, 33, 65, 48, 72, 74, 52] Order67ResidualSixteenS215N57CachedPerms Order67ResidualSixteenS215N57CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N57CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 33, 65, 48, 72, 74, 52] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 Order67ResidualSixteenS215N57CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS215N57CachedCheck0
  have h1 := Order67ResidualSixteenS215N57CachedCheck1
  have h2 := Order67ResidualSixteenS215N57CachedCheck2
  have h3 := Order67ResidualSixteenS215N57CachedCheck3
  have h4 := Order67ResidualSixteenS215N57CachedCheck4
  have h5 := Order67ResidualSixteenS215N57CachedCheck5
  have h6 := Order67ResidualSixteenS215N57CachedCheck6
  have h7 := Order67ResidualSixteenS215N57CachedCheck7
  have h8 := Order67ResidualSixteenS215N57CachedCheck8
  have h9 := Order67ResidualSixteenS215N57CachedCheck9
  have h10 := Order67ResidualSixteenS215N57CachedCheck10
  have h11 := Order67ResidualSixteenS215N57CachedCheck11
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS215N57CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, Bool.true_and]

theorem Order67ResidualSixteenS215N57CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[6, 33, 65, 48, 72, 74, 52] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 Order67ResidualSixteenS215N57CachedPerms Order67ResidualSixteenS215N57CachedWitnesses Order67ResidualSixteenS215N57CachedValidperms Order67ResidualSixteenS215N57CachedCover Order67ResidualSixteenS215N57CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS215N63CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 5, 0, 0, 0, 3, 3], [1, 0, 5, 6], []),
  ([5, 5, 0, 3, 3, 0, 0], [0, 1, 3, 4], []),
  ([4, 5, 5, 3, 3, 0, 4], [1, 2, 0, 6, 3, 4], []),
  ([4, 4, 0, 0, 0, 3, 3], [0, 1, 5, 6], []),
  ([5, 5, 0, 3, 4, 0, 0], [0, 1, 4, 3], []),
  ([4, 5, 4, 3, 3, 0, 4], [1, 0, 2, 6, 3, 4], []),
  ([4, 4, 5, 0, 0, 3, 4], [2, 0, 1, 6, 5], []),
  ([4, 5, 4, 3, 4, 0, 4], [1, 0, 2, 4, 6, 3], []),
  ([4, 5, 4, 4, 0, 3, 4], [1, 0, 2, 3, 6, 5], []),
  ([4, 4, 4, 0, 4, 3, 4], [0, 1, 2, 4, 6, 5], []),
  ([4, 4, 4, 3, 3, 0, 4], [0, 1, 2, 6, 3, 4], []),
  ([4, 4, 5, 3, 0, 4, 4], [2, 0, 1, 5, 6, 3], []),
  ([4, 4, 4, 4, 0, 4, 4], [0, 1, 2, 3, 5, 6], [])]

private def Order67ResidualSixteenS215N63CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 6, 5],
  ![1, 0, 2, 4, 3, 5, 6],
  ![1, 0, 2, 4, 3, 6, 5]]

private theorem Order67ResidualSixteenS215N63CachedValidperms :
    Order67ResidualSixteenS215N63CachedPerms.all (residualRootNeighborPermCheck #[10, 17, 96, 97, 98, 28, 28]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N63CachedCover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[10, 17, 96, 97, 98, 28, 28] Order67ResidualSixteenS215N63CachedPerms Order67ResidualSixteenS215N63CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N63CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 Order67ResidualSixteenS215N63CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS215N63CachedCheck0
  have h1 := Order67ResidualSixteenS215N63CachedCheck1
  have h2 := Order67ResidualSixteenS215N63CachedCheck2
  have h3 := Order67ResidualSixteenS215N63CachedCheck3
  have h4 := Order67ResidualSixteenS215N63CachedCheck4
  have h5 := Order67ResidualSixteenS215N63CachedCheck5
  have h6 := Order67ResidualSixteenS215N63CachedCheck6
  have h7 := Order67ResidualSixteenS215N63CachedCheck7
  have h8 := Order67ResidualSixteenS215N63CachedCheck8
  have h9 := Order67ResidualSixteenS215N63CachedCheck9
  have h10 := Order67ResidualSixteenS215N63CachedCheck10
  have h11 := Order67ResidualSixteenS215N63CachedCheck11
  have h12 := Order67ResidualSixteenS215N63CachedCheck12
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS215N63CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, Bool.true_and]

theorem Order67ResidualSixteenS215N63CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[10, 17, 96, 97, 98, 28, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 Order67ResidualSixteenS215N63CachedPerms Order67ResidualSixteenS215N63CachedWitnesses Order67ResidualSixteenS215N63CachedValidperms Order67ResidualSixteenS215N63CachedCover Order67ResidualSixteenS215N63CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS211N63CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 5, 0, 0, 0, 3, 3], [1, 0, 5, 6], []),
  ([5, 5, 0, 3, 3, 0, 0], [0, 1, 3, 4], []),
  ([4, 5, 4, 0, 3, 3, 4], [1, 0, 2, 6, 4, 5], []),
  ([4, 4, 5, 0, 0, 3, 3], [2, 0, 1, 5, 6], []),
  ([4, 4, 5, 0, 0, 3, 4], [2, 0, 1, 6, 5], []),
  ([4, 4, 4, 4, 3, 3, 4], [0, 1, 2, 3, 6, 4, 5], []),
  ([4, 4, 4, 3, 4, 3, 3], [0, 1, 2, 4, 3, 5, 6], []),
  ([4, 4, 4, 3, 3, 3, 4], [0, 1, 2, 6, 3, 4, 5], []),
  ([4, 4, 4, 3, 3, 4, 4], [0, 1, 2, 5, 6, 3, 4], []),
  ([4, 4, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5, 6], []),
  ([4, 4, 0, 4, 4, 3, 3], [0, 1, 3, 4, 5, 6], [])]

private def Order67ResidualSixteenS211N63CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 6, 5],
  ![1, 0, 2, 4, 3, 5, 6],
  ![1, 0, 2, 4, 3, 6, 5]]

private theorem Order67ResidualSixteenS211N63CachedValidperms :
    Order67ResidualSixteenS211N63CachedPerms.all (residualRootNeighborPermCheck #[10, 17, 96, 97, 98, 28, 28]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N63CachedCover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[10, 17, 96, 97, 98, 28, 28] Order67ResidualSixteenS211N63CachedPerms Order67ResidualSixteenS211N63CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N63CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[10, 17, 96, 97, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 Order67ResidualSixteenS211N63CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS211N63CachedCheck0
  have h1 := Order67ResidualSixteenS211N63CachedCheck1
  have h2 := Order67ResidualSixteenS211N63CachedCheck2
  have h3 := Order67ResidualSixteenS211N63CachedCheck3
  have h4 := Order67ResidualSixteenS211N63CachedCheck4
  have h5 := Order67ResidualSixteenS211N63CachedCheck5
  have h6 := Order67ResidualSixteenS211N63CachedCheck6
  have h7 := Order67ResidualSixteenS211N63CachedCheck7
  have h8 := Order67ResidualSixteenS211N63CachedCheck8
  have h9 := Order67ResidualSixteenS211N63CachedCheck9
  have h10 := Order67ResidualSixteenS211N63CachedCheck10
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS211N63CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, Bool.true_and]

theorem Order67ResidualSixteenS211N63CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[10, 17, 96, 97, 98, 28, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 Order67ResidualSixteenS211N63CachedPerms Order67ResidualSixteenS211N63CachedWitnesses Order67ResidualSixteenS211N63CachedValidperms Order67ResidualSixteenS211N63CachedCover Order67ResidualSixteenS211N63CachedChecked

end Erdos151.Order67
