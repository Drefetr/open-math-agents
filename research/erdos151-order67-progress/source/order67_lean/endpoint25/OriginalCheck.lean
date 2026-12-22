import order67_lean.endpoint25.Transport
import order67_lean.lower33.Lower33
import order67_lean.integration.Integration06

namespace Erdos151.Order67.Endpoint25

open Reduction Exterior41

example (small : ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False)
    (middle : ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) →
      26 ≤ highCount G → highCount G ≤ 32 → False)
    (inputs : ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) →
      NoSigning F → Complete F → 33 ≤ highCount F →
      (∃ book, Inputs F book) ∧ Floor125 F ∧ Hall27 F ∧ Histogram27 F)
    (slices : ∀ G F : Host, K4Free G → Cap G → ¬ Colourable (marked G) →
      Threshold.Output G F → 33 ≤ highCount F → highCount F ≤ 39 →
      WitnessCore.OrderFloor F 28 → False) :
    Threshold.NoObstruction :=
  Threshold.combine (lower33 small middle) inputs slices

example (small : Through25) (G : Host) (k : K4Free G) (c : Cap G)
    (h : highCount G = 25) : False := small G k c (by omega)

example (small : Through25) (G : Host) (k : K4Free G) (c : Cap G)
    (h : highCount G ≤ 26) : highCount G = 26 := by
  fail_if_success have _bad := small G k c h
  exact Nat.le_antisymm h (floor26 small G k c)

#print axioms transport
#print axioms endpoint_iff
#print axioms Through25
#print axioms floor26
#print axioms lower33
#print axioms Erdos151.Order67.Threshold.combine

end Erdos151.Order67.Endpoint25
