import order67_lean.master.Budget
import order67_lean.comparisonfloors.Terminal

/-! The weighted deletion comparison, with the same bare labels throughout. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices

abbrev fee28 := ComparisonFloors.theta

noncomputable def fees (G : Host) (P : Set67) : Int :=
  Exterior41.total fun v => keep (P v) (fee28 (into (Trim.bare G) P v))

noncomputable def wScore (G : Host) (r : V → Nat) (loss : Int) : Int :=
  29 * LowerPrices.width3 G r - 3 * Exterior41.total (fun x => fee28 (bareDegree G x)) + 3 * loss

end Erdos151.Order67.Master
