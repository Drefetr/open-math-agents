import Order67ResidualRootTripleWidths
import Order67ResidualSixteenPhysical
import Order67ResidualSixteenWidths

/-! Width coverage for a degree-seven cut of a sixteen-vertex `(4,4)` graph. -/
namespace Erdos151.Order67

/-- Every realizable row width has a search witness using the same widths at
its selected rows. The unselected rows may be shared across witnesses. -/
def residualSixteenWidthsCovered (outside neighbors : Array Nat)
    (witnesses : List ResidualRootTripleWidthWitness) : Bool :=
  (residualRootBoundedWidthCandidates 8 7 neighbors
    (residualRootEdgeBudget 8 7 outside neighbors 59)).all fun widths =>
      residualRootTripleWidthCovered widths witnesses

theorem residual_sixteen_covered_widths_excluded {outside neighbors : Array Nat}
    {masks : Nat → Nat} {common touching : Nat}
    (model : ResidualSixteenCutModel outside neighbors masks)
    (tables : ResidualRootPackedTablesValid 8 outside common touching)
    (witnesses : List ResidualRootTripleWidthWitness)
    (hCover : residualSixteenWidthsCovered outside neighbors witnesses = true)
    (hCheck : residualRootTripleWidthWitnessCheck 8 7 outside neighbors common touching witnesses = true) :
    False := by
  have hMem := residual_root_model_bounded_widths_mem model.cut model.pairWidth model.rowUpper
  exact residual_root_covered_width_witnesses_exclude model.cut model.columnTriples tables witnesses
    (List.all_eq_true.mp hCover _ hMem) hCheck

end Erdos151.Order67
