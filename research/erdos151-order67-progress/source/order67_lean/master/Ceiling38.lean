import order67_lean.master.Full38
import order67_lean.master.Band33

/-! Full and internal excess ceiling at 38 highs. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem ceiling38 (k : K4Free G) (cap : Cap G)
    (size : Reduction.highCount G = 38) {r : V → Nat} (L : Links G r)
    (h : ReducedInputs L) : full G ≤ 86 ∧ exc (J G) ≤ 86 := by
  have u := reduced_bound k cap size L h full38Checked
  have eq : value full38Book G r = full G := by
    apply total_congr
    intro v
    have mk : degree G v - Reduction.bareDegree G v = degree (marked G) v := by
      have := degree_split G v
      omega
    have mode : full38Book.slice = false := rfl
    by_cases a : active G v <;> simp [points,mode,key,mk,keep,a]
  rw [eq] at u
  change 100000000 * full G +
    ((-45167554) * 38 + (-239757761) * (67 - 38) + 0 - 0) +
    (0 * (supportSize G : Int) + 0 * exc (J G) + 0 * debt G) ≤
      full38Book.f.correction - 0 at u
  rw [show full38Book.f.correction = 19147 by decide +kernel] at u
  have := crossing_identity k
  have := crossing_nonneg G
  have := internal_even G
  constructor <;> omega

end Erdos151.Order67.Master
