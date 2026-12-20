import order67_lean.master.Full34
import order67_lean.master.Band33

/-! Full and internal excess ceiling at 34 highs. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem ceiling34 (k : K4Free G) (cap : Cap G)
    (size : Reduction.highCount G = 34) {r : V → Nat} (L : Links G r)
    (h : ReducedInputs L) : full G ≤ 82 ∧ exc (J G) ≤ 82 := by
  have u := reduced_bound k cap size L h full34Checked
  have eq : value full34Book G r = full G := by
    apply total_congr
    intro v
    have mk : degree G v - Reduction.bareDegree G v = degree (marked G) v := by
      have := degree_split G v
      omega
    have mode : full34Book.slice = false := rfl
    by_cases a : active G v <;> simp [points,mode,key,mk,keep,a]
  rw [eq] at u
  change 100000000 * full G +
    ((-20694100) * 34 + (-227518208) * (67 - 34) + 0 - 0) +
    (0 * (supportSize G : Int) + 0 * exc (J G) + 0 * debt G) ≤
      full34Book.f.correction - 0 at u
  rw [show full34Book.f.correction = 26109 by decide +kernel] at u
  have := crossing_identity k
  have := crossing_nonneg G
  have := internal_even G
  constructor <;> omega

end Erdos151.Order67.Master
