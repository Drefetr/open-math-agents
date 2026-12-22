import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootPairTables
import Order67ResidualSixteenNumericBatch3abc4a9ce931fa36
import Order67ResidualSixteenOrbit
import Order67ResidualSixteenS211N57CachedCheck3
import Order67ResidualSixteenS211N57CachedCheck4
import Order67ResidualSixteenS211N88CachedCheck0
import Order67ResidualSixteenS211N88CachedCheck1
import Order67ResidualSixteenS211N88CachedCheck2
import Order67ResidualSixteenS215N55CachedCheck0
import Order67ResidualSixteenS215N55CachedCheck1

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS211N88CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 4, 5, 4, 4, 0, 0], [2, 0, 1, 3, 4], [(0, 3, 4), (1, 3, 4)]),
  ([4, 4, 4, 4, 4, 0, 0], [0, 1, 2, 3, 4], [(0, 2, 4), (0, 3, 4), (1, 2, 4), (1, 3, 4)]),
  ([4, 4, 4, 4, 5, 0, 0], [4, 0, 1, 2, 3], [(0, 2, 4), (0, 3, 4), (1, 2, 4), (1, 3, 4)])]

private def Order67ResidualSixteenS211N88CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![1, 0, 3, 2, 4, 6, 5],
  ![2, 3, 0, 1, 4, 5, 6],
  ![3, 2, 1, 0, 4, 6, 5]]

private theorem Order67ResidualSixteenS211N88CachedValidperms :
    Order67ResidualSixteenS211N88CachedPerms.all (residualRootNeighborPermCheck #[34, 65, 40, 68, 96, 21, 26]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N88CachedCover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[34, 65, 40, 68, 96, 21, 26] Order67ResidualSixteenS211N88CachedPerms Order67ResidualSixteenS211N88CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N88CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[34, 65, 40, 68, 96, 21, 26] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 Order67ResidualSixteenS211N88CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS211N88CachedCheck0
  have h1 := Order67ResidualSixteenS211N88CachedCheck1
  have h2 := Order67ResidualSixteenS211N88CachedCheck2
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS211N88CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 ⊢
  simp only [h0, h1, h2, Bool.true_and]

theorem Order67ResidualSixteenS211N88CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[34, 65, 40, 68, 96, 21, 26] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 Order67ResidualSixteenS211N88CachedPerms Order67ResidualSixteenS211N88CachedWitnesses Order67ResidualSixteenS211N88CachedValidperms Order67ResidualSixteenS211N88CachedCover Order67ResidualSixteenS211N88CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS215N55CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 5, 4, 4, 4, 4, 0], [1, 0, 2, 3, 4, 5], []),
  ([4, 4, 4, 4, 4, 4, 0], [0, 1, 2, 3, 4, 5], [])]

private def Order67ResidualSixteenS215N55CachedPerms : List (Fin 7 -> Fin 7) := [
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

private theorem Order67ResidualSixteenS215N55CachedValidperms :
    Order67ResidualSixteenS215N55CachedPerms.all (residualRootNeighborPermCheck #[6, 9, 17, 34, 68, 72, 48]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N55CachedCover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[6, 9, 17, 34, 68, 72, 48] Order67ResidualSixteenS215N55CachedPerms Order67ResidualSixteenS215N55CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N55CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 9, 17, 34, 68, 72, 48] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 Order67ResidualSixteenS215N55CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS215N55CachedCheck0
  have h1 := Order67ResidualSixteenS215N55CachedCheck1
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS215N55CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 ⊢
  simp only [h0, h1, Bool.true_and]

theorem Order67ResidualSixteenS215N55CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[6, 9, 17, 34, 68, 72, 48] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 Order67ResidualSixteenS215N55CachedPerms Order67ResidualSixteenS215N55CachedWitnesses Order67ResidualSixteenS215N55CachedValidperms Order67ResidualSixteenS215N55CachedCover Order67ResidualSixteenS215N55CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS211N57CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 0, 5, 4, 4, 3, 3], [2, 0, 3, 4, 5, 6], []),
  ([4, 4, 0, 4, 5, 0, 3], [4, 0, 1, 3, 6], []),
  ([5, 4, 4, 4, 4, 0, 0], [0, 1, 2, 3, 4], []),
  ([4, 4, 4, 4, 4, 4, 3], [0, 1, 2, 3, 4, 5, 6], []),
  ([4, 4, 4, 4, 4, 3, 3], [0, 1, 2, 3, 4, 5, 6], [])]

private def Order67ResidualSixteenS211N57CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 4, 3, 6, 5]]

private theorem Order67ResidualSixteenS211N57CachedValidperms :
    Order67ResidualSixteenS211N57CachedPerms.all (residualRootNeighborPermCheck #[6, 33, 65, 48, 72, 74, 52]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N57CachedCover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[6, 33, 65, 48, 72, 74, 52] Order67ResidualSixteenS211N57CachedPerms Order67ResidualSixteenS211N57CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N57CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 33, 65, 48, 72, 74, 52] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 Order67ResidualSixteenS211N57CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS211N57CachedCheck0
  have h1 := Order67ResidualSixteenS211N57CachedCheck1
  have h2 := Order67ResidualSixteenS211N57CachedCheck2
  have h3 := Order67ResidualSixteenS211N57CachedCheck3
  have h4 := Order67ResidualSixteenS211N57CachedCheck4
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS211N57CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 ⊢
  simp only [h0, h1, h2, h3, h4, Bool.true_and]

theorem Order67ResidualSixteenS211N57CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[6, 33, 65, 48, 72, 74, 52] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 Order67ResidualSixteenS211N57CachedPerms Order67ResidualSixteenS211N57CachedWitnesses Order67ResidualSixteenS211N57CachedValidperms Order67ResidualSixteenS211N57CachedCover Order67ResidualSixteenS211N57CachedChecked

end Erdos151.Order67
