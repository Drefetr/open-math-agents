import order67_lean.lower33.Lower33

namespace Erdos151.Order67.Selection32
open Reduction Exterior41
open scoped Classical

abbrev Triple := Fin 3 → V → V → Bool
abbrev Spokes := Fin 3 → V → Bool

def Admissible (G : Host) (Y : Set67) (c : Triple) : Prop :=
  ∀ i, Good (inherited G Y) (c i)

def Covered (c : Triple) (x y : V) : Prop := ∃ i, c i x y = true

def Cover (G : Host) (Y : Set67) (c : Triple) : Prop :=
  ∀ x y, (inherited G Y).adj x y → Covered c x y

def Legal (G : Host) (L : Set67) (c : Triple) (u : Spokes) : Prop :=
  ∀ i x y, L x → L y → G.adj x y → ¬ (u i x = c i x y ∧ c i x y = u i y)

def Spread (L : Set67) (u : Spokes) : Prop := ∀ x, L x → ∃ i, u i x = true

noncomputable def used (L : Set67) (u : Spokes) (i : Fin 3) : Nat :=
  count fun y => L y ∧ u i y = true

noncomputable def copies (L : Set67) (u : Spokes) : Nat :=
  used L u 0 + used L u 1 + used L u 2

def highs (G : Host) : Set67 := fun v => 6 ≤ bareDegree G v
def outside (G : Host) := complement (active G)
def inactive (G : Host) : Set67 := fun v => outside G v ∧ ¬ highs G v
noncomputable def j (G : Host) (v : V) := into (marked G) (outside G) v
def link (G : Host) (Y : Set67) (v : V) : Set67 := fun x => Y x ∧ (marked G).adj v x

end Erdos151.Order67.Selection32
