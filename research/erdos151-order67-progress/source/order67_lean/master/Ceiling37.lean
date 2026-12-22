import order67_lean.master.Full37
import order67_lean.master.Band33

/-! Full and internal excess ceiling at 37 highs. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem ceiling37 (k : K4Free G) (cap : Cap G)
    (size : Reduction.highCount G = 37) {r : V → Nat} (L : Links G r)
    (h : ReducedInputs L) : full G ≤ 85 ∧ exc (J G) ≤ 84 := by
  have u := reduced_bound k cap size L h full37Checked
  have eq : value full37Book G r = full G := by
    apply total_congr
    intro v
    have mk : degree G v - Reduction.bareDegree G v = degree (marked G) v := by
      have := degree_split G v
      omega
    have mode : full37Book.slice = false := rfl
    by_cases a : active G v <;> simp [points,mode,key,mk,keep,a]
  rw [eq] at u
  change 100000000 * full G +
    ((-36528264) * 37 + (-240180576) * (67 - 37) + 0 - 0) +
    (0 * (supportSize G : Int) + 0 * exc (J G) + 0 * debt G) ≤
      full37Book.f.correction - 0 at u
  rw [show full37Book.f.correction = 27894 by decide +kernel] at u
  have := crossing_identity k
  have := crossing_nonneg G
  have := internal_even G
  constructor <;> omega

end Erdos151.Order67.Master
