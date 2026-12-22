import order67_lean.master.CensusInduction
import order67_lean.master.LateCaps

namespace Erdos151.Order67.Master.Region14
open Reduction Exterior41 Weighted27

/-- The final order-14 representative list is definitionally the 48 upper
matrices already verified in `LateMax`. -/
theorem splitRows13_eq_upper : childList13.map toRows = upperMatrices := by
  decide +kernel

theorem census14_upper : FourteenCensus := by
  intro X hXsat hXcap
  obtain ⟨r, hrmem, hlab⟩ := censusSplit14 X hXsat hXcap
  refine ⟨r, ?_, hlab⟩
  rw [← splitRows13_eq_upper]
  exact hrmem

theorem catalogue_final (G : Host) : Catalogue G :=
  catalogue_of_census census14_upper G

theorem finalCaps_all {G : Host} (q : DisjointCase G) : RegionCaps G :=
  finalCaps census14_upper q

end Erdos151.Order67.Master.Region14
