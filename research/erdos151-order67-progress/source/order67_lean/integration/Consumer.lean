import order67_lean.integration.Integration06

namespace Erdos151.Order67
open Reduction Exterior41

-- The strict inequality in Room is essential.
example : 41 - 30 < (12 : Nat) := by decide
example : ¬ (41 - 29 < (12 : Nat)) := by decide

example {G Q : Host} (h4 : K4Free G) (w : Witness G Q) : 12 ≤ order Q :=
  twelve_of_witness h4 w

example {G : Host} (h4 : K4Free G) (h : 30 ≤ highCount G) : Room G :=
  room_of_30 h4 h

example {G : Host} (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : 30 ≤ highCount G)
    (localData : ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) →
      NoSigning F → Complete F → 30 ≤ highCount F → ∃ book, Inputs F book) :
    WitnessCore.OrderFloor G 27 :=
  original_floor30 h4 cap bad h localData

example
    (lower : ∀ G : Host, K4Free G → Cap G → ¬ Colourable (marked G) → 33 ≤ highCount G)
    (localData : ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) →
      NoSigning F → Complete F → 33 ≤ highCount F →
      (∃ book, Inputs F book) ∧ Floor125 F ∧ Hall27 F ∧ Histogram27 F)
    (slices : ∀ G F : Host, K4Free G → Cap G → ¬ Colourable (marked G) →
      Threshold.Output G F → 33 ≤ highCount F → highCount F ≤ 39 →
      WitnessCore.OrderFloor F 28 → False) :
    Threshold.NoObstruction :=
  Threshold.combine lower localData slices

#print axioms Exterior41.twelve_of_witness
#print axioms Exterior41.room_of_30
#print axioms Exterior41.order27_of_30
#print axioms Exterior41.entry30
#print axioms Exterior41.original_floor30
#print axioms Threshold.combine
end Erdos151.Order67
