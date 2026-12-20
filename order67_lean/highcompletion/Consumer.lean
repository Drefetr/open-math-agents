import order67_lean.highcompletion.Transport
import order67_lean.highcompletion.Boundary

namespace Erdos151.Order67.HighCompletion
open Reduction Exterior41

variable {G H : Host}

example : ∀ F : Host, K4Free F → Cap F → ∃ K : Host, Extension F K := completeHigh

example (s : Extension G H) : Sub G H ∧ (∀ ⦃x y⦄, Bare G x y → Bare H x y) ∧
    (∀ S, Safe H S → Safe G S) ∧ K4Free H ∧ Cap H ∧ marked H = marked G ∧
    high H = high G ∧ highCount H = highCount G ∧ HighClosed H :=
  ⟨s.sub, s.bare, s.safe, s.k4, s.cap, s.marked_eq, s.high_eq, s.highCount_eq, s.closed⟩

example (s : Extension G H) {v : V} (lo : ¬ high G v) :
    H.adj v = G.adj v ∧ Bare H v = Bare G v ∧
    bareDegree H v = bareDegree G v ∧ degree H v = degree G v :=
  ⟨s.low_adj lo, s.low_bare lo, s.low_bareDegree lo, s.low_degree lo⟩

example (s : Extension G H) {x y : V} (hx : high G x) (hy : high G y)
    (ne : x ≠ y) (miss : ¬ H.adj x y) : ∃ z, H.adj x z ∧ H.adj y z :=
  s.closed.common (s.high_eq.symm ▸ hx) (s.high_eq.symm ▸ hy) ne miss

example (s : Extension G H) : (∀ Q, Witness H Q ↔ Witness G Q) ∧
    active H = active G ∧ supportSize H = supportSize G ∧ Lower33.J H = Lower33.J G ∧
    Lower33.exc (Lower33.J H) = Lower33.exc (Lower33.J G) ∧
    inducedExcess H = inducedExcess G ∧ debt H = debt G ∧ crossing H = crossing G ∧
    (∀ q, WitnessCore.OrderFloor H q ↔ WitnessCore.OrderFloor G q) :=
  ⟨s.witness_iff, s.active_eq, s.supportSize_eq, s.J_eq, s.exc_eq, s.inducedExcess_eq,
    s.debt_eq, s.crossing_eq, s.orderFloor_iff⟩

/-- One choice for every deletion set, with a floor on ambient witnesses only. -/
theorem oneHost (G : Host) (k : K4Free G) (c : Cap G) (bad : ¬ Colourable (marked G))
    {h q : Nat} (eq : highCount G = h) (floor : WitnessCore.OrderFloor G q) :
    ∃ H : Host, Extension G H ∧ ¬ Colourable (marked H) ∧ highCount H = h ∧
      WitnessCore.OrderFloor H q ∧ ∀ S : Set67, inherited H S = inherited G S ∧
        WitnessCore.live H S = WitnessCore.live G S := by
  obtain ⟨H, s, badH, rows⟩ := simultaneous G k c bad
    (fun F S => inherited F S = inherited G S ∧ WitnessCore.live F S = WitnessCore.live G S)
    (fun _ t _ S => ⟨t.inherited_eq S, t.live_eq S⟩)
  exact ⟨H, s, badH, s.highCount_eq.trans eq, (s.orderFloor_iff q).mpr floor, rows⟩

example {h : Nat}
    (exclude : ∀ K : Host, K4Free K → Cap K → ¬ Colourable (marked K) →
      HighClosed K → highCount K = h → False) :
    ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) → highCount F = h → False :=
  excludeAt exclude

example (small : ∀ F : Host, K4Free F → Cap F → highCount F ≤ 25 → False)
    (middle : ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) →
      HighClosed F → 26 ≤ highCount F → highCount F ≤ 32 → False) :
    ∀ F : Host, K4Free F → Cap F → ¬ Colourable (marked F) → 33 ≤ highCount F :=
  lower33_of_cases small middle

#print axioms highClosed_iff
#print axioms HighClosed.common
#print axioms HighClosed.bare_iff
#print axioms HighClosed.alternative
#print axioms step_strict
#print axioms Reach.fills
#print axioms Reach.k4free
#print axioms Reach.new_edge
#print axioms Reach.low_adj
#print axioms Reach.low_bare
#print axioms Reach.high_eq
#print axioms completeHigh
#print axioms Extension.low_adj
#print axioms Extension.low_bare
#print axioms Extension.low_degree
#print axioms Extension.low_bareDegree
#print axioms Extension.noncolourable
#print axioms induced_eq_exc
#print axioms Extension.witness_iff
#print axioms Extension.active_eq
#print axioms Extension.supportSize_eq
#print axioms Extension.inherited_eq
#print axioms Extension.live_eq
#print axioms Extension.J_eq
#print axioms Extension.exc_eq
#print axioms Extension.inducedExcess_eq
#print axioms Extension.crossing_eq
#print axioms Extension.fullExcess_eq
#print axioms Extension.active_low
#print axioms Extension.debt_eq
#print axioms Extension.orderFloor_iff
#print axioms Extension.rankBound_iff
#print axioms simultaneous
#print axioms excludeAt
#print axioms lower33_of_cases
#print axioms oneHost
#print axioms Boundary.unrestricted_changes_count
end Erdos151.Order67.HighCompletion
