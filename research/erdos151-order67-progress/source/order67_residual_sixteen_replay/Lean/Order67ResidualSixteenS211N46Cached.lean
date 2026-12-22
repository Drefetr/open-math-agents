import Order67ResidualSixteenOrbit
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67ResidualSixteenS211N46CachedCheck0

/-! Generated sparse-rooted cut witnesses. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def witnesses : List ResidualRootTripleWidthWitness := [
  ([5, 4, 4, 4, 4, 4, 0], [0, 1, 2, 3, 4, 5], [])]

private def perms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 3, 2, 5, 4, 6]]

private theorem validPerms :
    perms.all (residualRootNeighborPermCheck #[2, 65, 24, 36, 68, 72, 50]) = true := by
  decide +kernel

private theorem cover :
    residualSixteenOrbitWidthsCovered #[12, 48, 81, 161, 134, 74, 164, 88] #[2, 65, 24, 36, 68, 72, 50] perms witnesses = true := by
  decide +kernel

private theorem checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[2, 65, 24, 36, 68, 72, 50] 6277101735386703152033556252591221224735761190757565006647 113379904754063446484605396734027438853412806599109687270709542313524694351872 residualRootWidthOptions211 witnesses = true := by
  have h0 := Order67ResidualSixteenS211N46CachedCheck0
  simp only [residualRootTripleWidthWitnessCheckWithOptions, witnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 ⊢
  simp only [h0]

theorem Order67ResidualSixteenS211N46CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[12, 48, 81, 161, 134, 74, 164, 88] #[2, 65, 24, 36, 68, 72, 50] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_211 residual_root_width_options_211 perms witnesses validPerms cover checked

end Erdos151.Order67
