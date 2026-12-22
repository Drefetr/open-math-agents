import Order67Generalisation12Q55SemanticCutLuna

/-! Small arithmetic layer for the q=55, high-count-12 recurrence row. -/

namespace Erdos151.Order67.Generalisation12.Luna

/-- The exact final divisions in the two recurrence cuts. The six local minima are the only
nonlinear recurrence outputs used by these rows. -/
theorem q55_affine_rows_of_recurrence_local_cuts
    {c30 l30 f30 c35 l35 f35 : Nat}
    (hc30 : 33861 ≤ c30) (hl30 : 32904 ≤ l30) (hf30 : 31312 ≤ f30)
    (hc35 : 33979 ≤ c35) (hl35 : 33547 ≤ l35) (hf35 : 32718 ≤ f35) :
    22001 ≤ (14 * c30 + 29 * l30 + 12 * f30 + 81) / 82 ∧
    21410 ≤ (14 * c35 + 29 * l35 + 12 * f35 + 85) / 86 := by
  constructor <;> omega

#print axioms q55_affine_rows_of_recurrence_local_cuts

end Erdos151.Order67.Generalisation12.Luna
