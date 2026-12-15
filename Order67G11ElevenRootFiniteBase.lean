import Order67G11ZeroPay
import Order67G11ZeroAtlasData

/-! A private group forces a contact when its private vertices, a
maximum permissible set of anchor neighbours, and one further vertex
would otherwise extend the safe set. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset ZeroCover
open scoped Classical

def Forced {n : Nat} (D : Data n) (g : Link n) (y : Fin 67) (z : Fin n) : Prop :=
  ∃ U : List (Fin n), U.Nodup ∧ U ⊆ D.nodes y ∧ U.length = D.cost y ∧
    (∀ e ∈ edges g, within U e = true → (D.supports e).card ≤ 1) ∧
    D.belongs y z = false ∧ ∀ i ∈ U, g z i = false

variable (D : Data 6) (g : Link 6)

def Unmatched : Prop :=
  ∃ W : Finset (Fin 6), (W.card = 1 ∨ W.card = 3) ∧
    ∀ i ∈ W, ∀ j ∉ W, g i j = true →
      (∀ a ∈ D.S, D.belongs a i = true → D.belongs a j = true) ∨
      (∀ a ∈ D.S, D.belongs a j = true → D.belongs a i = true)

def Test (c : Nat) : Prop :=
  ∀ {D : Data 6}, D.Valid (adj 6 c) → D.S.card = 11 →
    (∑ y ∈ D.S, D.cost y) = 8 →
    (∀ z : Fin 6, ∃ a ∈ D.S, D.belongs a z = true) →
    ∀ pay : Fin 67 → Nat,
    (∀ y ∈ D.S, (univ.filter (Forced D (adj 6 c) y)).card ≤ pay y) →
    (∀ y ∈ D.S, D.cost y = 1 → 3 ≤ pay y) →
    (∑ y ∈ D.S, ((D.nodes y).length + pay y)) +
      (∑ i, (univ.filter fun j => adj 6 c i j).card) ≤ 78 →
    Unmatched D (adj 6 c) ∧
      ¬ (∀ y ∈ D.S, D.cost y = 0 → 7 ≤ pay y)

end Erdos151.Order67.G11.PureAnchor.Eleven
