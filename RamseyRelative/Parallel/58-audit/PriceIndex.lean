import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Price58

/-- Layers are indexed by S. Different layers may have the same home. -/
structure Design (V : Type) [DecidableEq V] (h : ℕ) where
  zero : V
  S : Finset V
  home : V → V
  N : V → Finset V
  A : Finset V → Prop
  B : Finset V → Prop
  large : h < S.card
  not_zero : zero ∉ S
  origin : N zero = S
  homes : ∀ i ∈ S, home i ∈ S
  star : ∀ j ∉ S, A (N j)
  hit : ∀ t, A t → ∃ i ∈ S, home i ∈ t
  avoid : ∀ D : Finset V, D.card ≤ 2*h →
    ∃ t, A t ∧ Disjoint t D ∧ ∃ i ∈ S, home i ∈ t ∧
      ∀ j ∈ S, home j ∈ t → j = i
  near : ∀ D : Finset V, D.card ≤ 2*h → zero ∉ D →
    ∃ t, B t ∧ Disjoint t D ∧ Disjoint t S
  a_card : ∀ t, A t → t.card = S.card
  b_card : ∀ t, B t → t.card = S.card
  a_zero : ∀ t, A t → zero ∉ t
  b_zero : ∀ t, B t → zero ∈ t
  b_disj : ∀ t, B t → Disjoint t S
  independent : ∀ t, A t ∨ B t → ∀ i ∈ t, Disjoint (N i) t
  symmetric : ∀ i j, i ∈ N j ↔ j ∈ N i

end Price58
