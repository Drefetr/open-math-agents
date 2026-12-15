import Order67G11ElevenRootFiniteBase
import Order67G11ElevenRootSmallAtlas

/-! Necessary conditions on the five-vertex support pattern. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset ZeroCover
open scoped Classical

namespace Test5
variable (D : Data 5) (g : Link 5)

def anchors (i : Fin 5) := D.S.filter fun a => D.belongs a i

def possible (i j : Fin 5) : Prop :=
  g i j = true ∧ (anchors D i ∩ anchors D j).Nonempty ∧
    ¬ anchors D i ⊆ anchors D j ∧ ¬ anchors D j ⊆ anchors D i

def two : Prop :=
  ∃ i j u v, possible D g i j ∧ possible D g u v ∧
    i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v

def free : Prop :=
  ∀ i j k, ¬ (g i j = true ∧ g i k = true ∧ g j k = true)

def filled := D.S.filter fun a => D.cost a = 0

def bonus : Prop :=
  (filled D).card = 7 ∧ ∃ i, (anchors D i).card = 2 ∧
    (univ.filter fun j => g i j).card = 2 ∧ ∀ j, ¬ possible D g i j

def required (pay : Fin 67 → Nat) : Prop :=
  (∀ y ∈ D.S, (univ.filter (Forced D g y)).card ≤ pay y) ∧
  (∀ y ∈ D.S, D.cost y = 1 → 2 ≤ pay y ∧ (free g → 3 ≤ pay y)) ∧
  (∀ y ∈ filled D, 5 ≤ pay y ∧ (¬ two D g → 6 ≤ pay y) ∧
    ((∀ i j, ¬ possible D g i j) → 7 ≤ pay y)) ∧
  (∑ y ∈ D.S, ((D.nodes y).length + pay y)) +
      (∑ i, (univ.filter fun j => g i j).card) ≤ 65 ∧
  (∀ b : Nat, (b = 0 ∨ (b = 2 ∧ bonus D g)) →
    14*(filled D).card + (∑ y ∈ D.S, (D.nodes y).length) + b ≤
      2*(∑ y ∈ filled D, pay y) + 8*(11-(filled D).card) + 3)

end Test5

def Test5 (c : Nat) : Prop :=
  ∀ {D : Data 5}, D.Valid (adj 5 c) → D.S.card = 11 →
    (∑ y ∈ D.S, D.cost y) = 6 →
    (∀ z : Fin 5, ∃ a ∈ D.S, D.belongs a z = true) →
    ∀ pay : Fin 67 → Nat, Test5.required D (adj 5 c) pay → False

end Erdos151.Order67.G11.PureAnchor.Eleven
