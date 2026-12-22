import order67_lean.exterior41.Selection

/-! From the small original endpoint to the lower-bound input of Threshold.combine. -/
namespace Erdos151.Order67.Endpoint25

open Reduction
open Exterior41 (Host)

/-- The input is colour-independent. This is the exact type required of exclude25. -/
def Through25 : Prop :=
  ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False

theorem floor26 (small : Through25) (G : Host) (k : K4Free G) (c : Cap G) :
    26 ≤ highCount G :=
  Nat.lt_of_not_ge (small G k c)

/-- Check the short interval only on the original host. -/
theorem lower33 (small : Through25)
    (middle : ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) →
      26 ≤ highCount G → highCount G ≤ 32 → False) :
    ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) → 33 ≤ highCount G :=
  fun G k c bad => Nat.lt_of_not_ge (middle G k c bad (floor26 small G k c))

end Erdos151.Order67.Endpoint25
