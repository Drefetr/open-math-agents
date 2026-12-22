import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootPairTables
import Order67ResidualSixteenNumericBatch005e459f9be139ce
import Order67ResidualSixteenNumericBatch47d31ece583a13c0
import Order67ResidualSixteenNumericBatchaeb578b50fa3aa93
import Order67ResidualSixteenNumericBatchbf733a5bbcecb19a
import Order67ResidualSixteenNumericBatchbffd721315a6992f
import Order67ResidualSixteenNumericBatchd336935cbac54e8a
import Order67ResidualSixteenNumericBatche6c46e2a454afcc1
import Order67ResidualSixteenNumericBatchf2f2145b2f0e3ff2
import Order67ResidualSixteenNumericBatchfd84a7c049edd0d6
import Order67ResidualSixteenOrbit
import Order67ResidualSixteenS211N56CachedCheck10
import Order67ResidualSixteenS211N56CachedCheck11
import Order67ResidualSixteenS211N56CachedCheck12
import Order67ResidualSixteenS211N56CachedCheck13
import Order67ResidualSixteenS211N56CachedCheck3
import Order67ResidualSixteenS211N56CachedCheck4
import Order67ResidualSixteenS211N56CachedCheck5
import Order67ResidualSixteenS211N56CachedCheck8
import Order67ResidualSixteenS211N56CachedCheck9
import Order67ResidualSixteenS215N76CachedCheck17
import Order67ResidualSixteenS215N76CachedCheck20
import Order67ResidualSixteenS215N76CachedCheck21
import Order67ResidualSixteenS215N76CachedCheck22
import Order67ResidualSixteenS215N76CachedCheck23
import Order67ResidualSixteenS215N76CachedCheck24
import Order67ResidualSixteenS215N76CachedCheck25
import Order67ResidualSixteenS215N76CachedCheck26

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS211N56CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([5, 0, 3, 3, 3, 0, 0], [0, 2, 3, 4], []),
  ([5, 0, 4, 3, 3, 0, 0], [0, 2, 3, 4], []),
  ([5, 3, 3, 3, 4, 3, 4], [0, 4, 6, 1, 2, 3, 5], []),
  ([4, 3, 3, 3, 3, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([4, 3, 4, 3, 3, 3, 4], [0, 2, 6, 1, 3, 4, 5], []),
  ([4, 3, 4, 4, 3, 3, 4], [0, 2, 3, 6, 1, 4, 5], []),
  ([4, 3, 4, 3, 3, 3, 3], [0, 2, 1, 3, 4, 5, 6], []),
  ([4, 3, 4, 3, 3, 4, 4], [0, 2, 5, 6, 1, 3, 4], []),
  ([4, 4, 4, 3, 3, 0, 4], [0, 1, 2, 6, 3, 4], []),
  ([4, 3, 3, 4, 3, 3, 4], [0, 3, 6, 1, 2, 4, 5], []),
  ([4, 3, 3, 4, 3, 4, 4], [0, 3, 5, 6, 1, 2, 4], []),
  ([4, 4, 3, 3, 3, 0, 4], [0, 1, 6, 2, 3, 4], []),
  ([4, 4, 4, 3, 3, 3, 3], [0, 1, 2, 3, 4, 5, 6], []),
  ([4, 3, 3, 3, 3, 4, 4], [0, 5, 6, 1, 2, 3, 4], [])]

private def Order67ResidualSixteenS211N56CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 6, 5],
  ![0, 1, 2, 4, 3, 5, 6],
  ![0, 1, 2, 4, 3, 6, 5],
  ![0, 2, 1, 5, 6, 3, 4],
  ![0, 2, 1, 5, 6, 4, 3],
  ![0, 2, 1, 6, 5, 3, 4],
  ![0, 2, 1, 6, 5, 4, 3]]

private theorem Order67ResidualSixteenS211N56CachedValidperms :
    Order67ResidualSixteenS211N56CachedPerms.all (residualRootNeighborPermCheck #[6, 25, 97, 98, 98, 28, 28]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N56CachedCover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[6, 25, 97, 98, 98, 28, 28] Order67ResidualSixteenS211N56CachedPerms Order67ResidualSixteenS211N56CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS211N56CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 Order67ResidualSixteenS211N56CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS211N56CachedCheck0
  have h1 := Order67ResidualSixteenS211N56CachedCheck1
  have h2 := Order67ResidualSixteenS211N56CachedCheck2
  have h3 := Order67ResidualSixteenS211N56CachedCheck3
  have h4 := Order67ResidualSixteenS211N56CachedCheck4
  have h5 := Order67ResidualSixteenS211N56CachedCheck5
  have h6 := Order67ResidualSixteenS211N56CachedCheck6
  have h7 := Order67ResidualSixteenS211N56CachedCheck7
  have h8 := Order67ResidualSixteenS211N56CachedCheck8
  have h9 := Order67ResidualSixteenS211N56CachedCheck9
  have h10 := Order67ResidualSixteenS211N56CachedCheck10
  have h11 := Order67ResidualSixteenS211N56CachedCheck11
  have h12 := Order67ResidualSixteenS211N56CachedCheck12
  have h13 := Order67ResidualSixteenS211N56CachedCheck13
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS211N56CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Bool.true_and]

theorem Order67ResidualSixteenS211N56CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[6, 25, 97, 98, 98, 28, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 Order67ResidualSixteenS211N56CachedPerms Order67ResidualSixteenS211N56CachedWitnesses Order67ResidualSixteenS211N56CachedValidperms Order67ResidualSixteenS211N56CachedCover Order67ResidualSixteenS211N56CachedChecked

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def Order67ResidualSixteenS215N76CachedWitnesses : List ResidualRootTripleWidthWitness := [
  ([4, 5, 5, 3, 3, 3, 0], [1, 2, 0, 3, 4, 5], []),
  ([5, 0, 4, 3, 4, 3, 0], [0, 2, 4, 3, 5], []),
  ([5, 4, 5, 3, 4, 3, 0], [0, 2, 1, 4, 3, 5], []),
  ([5, 4, 5, 3, 3, 3, 3], [0, 2, 1, 3, 4, 5, 6], []),
  ([4, 4, 5, 3, 4, 3, 0], [2, 0, 1, 4, 3, 5], []),
  ([4, 5, 5, 3, 4, 3, 0], [1, 2, 0, 4, 3, 5], []),
  ([4, 4, 5, 3, 3, 0, 4], [2, 0, 1, 6, 3, 4], []),
  ([4, 4, 4, 4, 0, 3, 0], [0, 1, 2, 3, 5], [(0, 1, 2), (0, 2, 5), (2, 3, 5)]),
  ([5, 4, 5, 3, 3, 4, 3], [0, 2, 1, 5, 3, 4, 6], []),
  ([5, 4, 4, 3, 3, 3, 4], [0, 1, 2, 6, 3, 4, 5], []),
  ([5, 4, 5, 3, 3, 0, 4], [0, 2, 1, 6, 3, 4], []),
  ([4, 4, 5, 3, 3, 4, 3], [2, 0, 1, 5, 3, 4, 6], []),
  ([5, 5, 5, 3, 3, 0, 0], [0, 1, 2, 3, 4], []),
  ([0, 4, 5, 3, 4, 4, 3], [2, 1, 4, 5, 3, 6], []),
  ([4, 4, 5, 4, 3, 0, 4], [2, 0, 1, 3, 6, 4], []),
  ([4, 4, 5, 4, 4, 3, 3], [2, 0, 1, 3, 4, 5, 6], []),
  ([5, 4, 4, 4, 3, 0, 4], [0, 1, 2, 3, 6, 4], []),
  ([4, 0, 4, 3, 3, 3, 3], [0, 2, 3, 4, 5, 6], []),
  ([4, 4, 5, 4, 3, 3, 3], [2, 0, 1, 3, 4, 5, 6], []),
  ([5, 4, 4, 4, 4, 3, 0], [0, 1, 2, 3, 4, 5], []),
  ([4, 4, 5, 4, 3, 4, 3], [2, 0, 1, 3, 5, 4, 6], []),
  ([4, 4, 4, 3, 3, 3, 4], [0, 1, 2, 6, 3, 4, 5], []),
  ([4, 4, 4, 3, 4, 3, 4], [0, 1, 2, 4, 6, 3, 5], []),
  ([0, 4, 4, 3, 3, 3, 3], [1, 2, 3, 4, 5, 6], []),
  ([5, 4, 4, 3, 3, 4, 4], [0, 1, 2, 5, 6, 3, 4], []),
  ([4, 4, 4, 4, 3, 4, 4], [0, 1, 2, 3, 5, 6, 4], []),
  ([4, 4, 4, 3, 3, 4, 4], [0, 1, 2, 5, 6, 3, 4], [])]

private def Order67ResidualSixteenS215N76CachedPerms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 4, 3, 6, 5]]

private theorem Order67ResidualSixteenS215N76CachedValidperms :
    Order67ResidualSixteenS215N76CachedPerms.all (residualRootNeighborPermCheck #[24, 40, 80, 67, 37, 82, 44]) = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N76CachedCover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[24, 40, 80, 67, 37, 82, 44] Order67ResidualSixteenS215N76CachedPerms Order67ResidualSixteenS215N76CachedWitnesses = true := by
  decide +kernel

private theorem Order67ResidualSixteenS215N76CachedChecked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[24, 40, 80, 67, 37, 82, 44] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 Order67ResidualSixteenS215N76CachedWitnesses = true := by
  have h0 := Order67ResidualSixteenS215N76CachedCheck0
  have h1 := Order67ResidualSixteenS215N76CachedCheck1
  have h2 := Order67ResidualSixteenS215N76CachedCheck2
  have h3 := Order67ResidualSixteenS215N76CachedCheck3
  have h4 := Order67ResidualSixteenS215N76CachedCheck4
  have h5 := Order67ResidualSixteenS215N76CachedCheck5
  have h6 := Order67ResidualSixteenS215N76CachedCheck6
  have h7 := Order67ResidualSixteenS215N76CachedCheck7
  have h8 := Order67ResidualSixteenS215N76CachedCheck8
  have h9 := Order67ResidualSixteenS215N76CachedCheck9
  have h10 := Order67ResidualSixteenS215N76CachedCheck10
  have h11 := Order67ResidualSixteenS215N76CachedCheck11
  have h12 := Order67ResidualSixteenS215N76CachedCheck12
  have h13 := Order67ResidualSixteenS215N76CachedCheck13
  have h14 := Order67ResidualSixteenS215N76CachedCheck14
  have h15 := Order67ResidualSixteenS215N76CachedCheck15
  have h16 := Order67ResidualSixteenS215N76CachedCheck16
  have h17 := Order67ResidualSixteenS215N76CachedCheck17
  have h18 := Order67ResidualSixteenS215N76CachedCheck18
  have h19 := Order67ResidualSixteenS215N76CachedCheck19
  have h20 := Order67ResidualSixteenS215N76CachedCheck20
  have h21 := Order67ResidualSixteenS215N76CachedCheck21
  have h22 := Order67ResidualSixteenS215N76CachedCheck22
  have h23 := Order67ResidualSixteenS215N76CachedCheck23
  have h24 := Order67ResidualSixteenS215N76CachedCheck24
  have h25 := Order67ResidualSixteenS215N76CachedCheck25
  have h26 := Order67ResidualSixteenS215N76CachedCheck26
  simp only [residualRootTripleWidthWitnessCheckWithOptions, Order67ResidualSixteenS215N76CachedWitnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 ⊢
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, Bool.true_and]

theorem Order67ResidualSixteenS215N76CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[24, 40, 80, 67, 37, 82, 44] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 Order67ResidualSixteenS215N76CachedPerms Order67ResidualSixteenS215N76CachedWitnesses Order67ResidualSixteenS215N76CachedValidperms Order67ResidualSixteenS215N76CachedCover Order67ResidualSixteenS215N76CachedChecked

end Erdos151.Order67
