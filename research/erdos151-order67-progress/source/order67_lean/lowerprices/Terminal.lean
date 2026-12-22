import order67_lean.lowerprices.Comparison
import order67_lean.lowerprices.Wide26

namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41 Lower33

/-- A surviving comparison pair and payment from a single deletion sequence.
The two masses count incidences. The comparison pair must be on the same set. -/
def Paid (G : Host) (k : V → Nat) (loss : Int) : Prop :=
  ∃ (j : Nat) (P : Set67) (R B : Host) (payment : Int),
    j ≤ 12 ∧ count P = 67-j ∧ ComparisonOK G P R ∧ ComparisonOK G P B ∧
    1336-loss ≤ 4 * (ComparisonFloors.val floors56 j : Int) + payment ∧
    3 * (mass R P P + mass B P P + payment) ≤ width3 G k

variable {G : Host} {k : V → Nat}
theorem paid_row (nine : ComparisonFloors.Nine) (elem : ComparisonFloors.Elementary)
    (cap : Cap G) {loss : Int} (p : Paid G k loss) :
    DeletionRow G k false loss := by
  obtain ⟨_,_,_,_,_,hi,sz,r,b,lo,up⟩ := p
  have low := terminal56 nine elem cap r b hi sz
  change 0 ≤ width3 G k + 3 * (loss - 1336)
  omega

/-- Lean 24 may expose the ordinary comparison pair and payment instead of
folding the comparison floor into a bound on width. Only initial rows enter. -/
theorem live_of_paid (nine : ComparisonFloors.Nine) (elem : ComparisonFloors.Elementary)
    (cap : Cap G)
    (paid : 21 ≤ supportSize G → supportSize G ≤ 41 → 8 ≤ exc (J G) →
      exc (J G) ≤ 102 → exc (J G) % 2 = 0 →
      14 * (supportSize G : Int) ≤ 48 * exc (J G) →
      exc (J G) ≤ debt G → debt G ≤ 5 * (supportSize G : Int) →
      Paid G k (loss26 G)) : Live26 G k :=
  fun t u e f ev d x y => paid_row nine elem cap (paid t u e f ev d x y)

end Erdos151.Order67.LowerPrices
