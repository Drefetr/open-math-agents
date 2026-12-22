import order67_lean.reduction.Basic

/-! Spanning restrictions and the one-edge exception allowed in a vertex link. -/

namespace Erdos151.Order67.WitnessCore

open Erdos151.Order67.Reduction

variable {V : Type}

/-- Individual support. An isolated vertex is still in the ambient type. -/
def support (Q : Graph V) (v : V) : Prop := ∃ y, Q.adj v y

def restrict (Q : Graph V) (S : V → Prop) : Graph V where
  adj x y := Q.adj x y ∧ S x ∧ S y
  symm := fun h => ⟨Q.symm h.1, h.2.2, h.2.1⟩
  loopless := fun x h => Q.loopless x h.1

/-- Mark first, then restrict. The completing vertex may lie outside S. -/
def inherited (G : Graph V) (S : V → Prop) := restrict (marked G) S

/-- All internal edges, if any, are the same unordered pair. -/
def OneInside (G : Graph V) (S : V → Prop) (b : V → Bool) : Prop :=
  ∀ ⦃x y z w⦄, S x → S y → G.adj x y → b x = b y →
    S z → S w → G.adj z w → b z = b w →
    (x = z ∧ y = w) ∨ (x = w ∧ y = z)

def Split (G : Graph V) (S : V → Prop) : Prop := ∃ b, OneInside G S b

end Erdos151.Order67.WitnessCore
