import Order67ResidualSixteenOrbit
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67ResidualSixteenS215N40CachedCheck0

/-! Generated sparse-rooted cut witnesses. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def witnesses : List ResidualRootTripleWidthWitness := [
  ([5, 5, 4, 4, 4, 4, 0], [0, 1, 2, 3, 4, 5], [])]

private def perms : List (Fin 7 -> Fin 7) := [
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

private theorem validPerms :
    perms.all (residualRootNeighborPermCheck #[2, 1, 24, 36, 68, 72, 48]) = true := by
  decide +kernel

private theorem cover :
    residualSixteenOrbitWidthsCovered #[14, 49, 81, 161, 134, 74, 164, 88] #[2, 1, 24, 36, 68, 72, 48] perms witnesses = true := by
  decide +kernel

private theorem checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[2, 1, 24, 36, 68, 72, 48] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 witnesses = true := by
  have h0 := Order67ResidualSixteenS215N40CachedCheck0
  simp only [residualRootTripleWidthWitnessCheckWithOptions, witnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 ⊢
  simp only [h0]

theorem Order67ResidualSixteenS215N40CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[14, 49, 81, 161, 134, 74, 164, 88] #[2, 1, 24, 36, 68, 72, 48] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_215 residual_root_width_options_215 perms witnesses validPerms cover checked

end Erdos151.Order67
