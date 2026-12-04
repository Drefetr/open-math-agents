import Order67ResidualSixteenOrbit
import Order67ResidualRootPairTables
import Order67ResidualRootPackedWidthOptions
import Order67ResidualSixteenS243N70CachedCheck0

/-! Generated sparse-rooted cut witnesses. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def witnesses : List ResidualRootTripleWidthWitness := [
  ([5, 4, 0, 4, 3, 0, 0], [0, 1, 3, 4], [])]

private def perms : List (Fin 7 -> Fin 7) := [
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 2, 1, 3, 4, 6, 5]]

private theorem validPerms :
    perms.all (residualRootNeighborPermCheck #[16, 36, 66, 96, 97, 26, 28]) = true := by
  decide +kernel

private theorem cover :
    residualSixteenOrbitWidthsCovered #[18, 33, 72, 132, 193, 194, 52, 56] #[16, 36, 66, 96, 97, 26, 28] perms witnesses = true := by
  decide +kernel

private theorem checked :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[16, 36, 66, 96, 97, 26, 28] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 witnesses = true := by
  have h0 := Order67ResidualSixteenS243N70CachedCheck0
  simp only [residualRootTripleWidthWitnessCheckWithOptions, witnesses, List.all_cons, List.all_nil, Bool.and_true] at h0 ⊢
  simp only [h0]

theorem Order67ResidualSixteenS243N70CachedExcluded {masks : Nat -> Nat}
    (model : ResidualSixteenCutModel #[18, 33, 72, 132, 193, 194, 52, 56] #[16, 36, 66, 96, 97, 26, 28] masks) : False := by
  exact residual_sixteen_covered_orbit_widths_excluded_with_options model
    residual_root_pair_tables_243 residual_root_width_options_243 perms witnesses validPerms cover checked

end Erdos151.Order67
