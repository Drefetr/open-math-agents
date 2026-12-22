import order67_lean.endpoint25.Range
import order67_lean.integration.Integration06

namespace Erdos151.Order67.Endpoint25
open Reduction Exterior41

example (prev : ∀ G : Host, K4Free G → highCount G ≤ 24 → ∃ S, 14 ≤ count S ∧ Safe G S)
    (last : ∀ G : Host, K4Free G → Cap G → highCount G = 25 → False)
    (G : Host) (k : K4Free G) (cap : Cap G) (h : highCount G = 25) : False :=
  from24and25 prev last G k cap (Nat.le_of_eq h)

example (prev : ∀ G : Host, K4Free G → highCount G ≤ 24 → ∃ S, 14 ≤ count S ∧ Safe G S)
    (last : ∀ G : Host, K4Free G → Cap G → highCount G = 25 → False)
    (G : Host) (k : K4Free G) (cap : Cap G) (h : highCount G ≤ 26) : highCount G = 26 := by
  fail_if_success have wrong : False := from24and25 prev last G k cap h
  exact Nat.le_antisymm h (Nat.lt_of_not_ge (from24and25 prev last G k cap))

theorem assemble
    (small : ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False)
    (cases : Fixed 26 ∧ Fixed 27 ∧ Fixed 28 ∧ Fixed 29 ∧ Fixed 30 ∧ Fixed 31 ∧ Fixed 32)
    (inputs : ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) →
      NoSigning F → Complete F → 33 ≤ highCount F →
      (∃ book, Inputs F book) ∧ Floor125 F ∧ Hall27 F ∧ Histogram27 F)
    (slices : ∀ G F : Host, K4Free G → Cap G → ¬ Colourable (marked G) →
      Threshold.Output G F → 33 ≤ highCount F → highCount F ≤ 39 →
      WitnessCore.OrderFloor F 28 → False) :
    Threshold.NoObstruction :=
  Threshold.combine ((seven_iff small).mpr cases) inputs slices

#print axioms cap_iff_missing
#print axioms step_iff
#print axioms from24and25
#print axioms Fixed
#print axioms seven_iff
#print axioms assemble

end Erdos151.Order67.Endpoint25
