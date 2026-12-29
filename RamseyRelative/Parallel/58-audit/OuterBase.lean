import GroupProfile
import Mathlib.Data.Fintype.Basic

namespace Price58
open Finset
variable {V U : Type} [DecidableEq V] [Fintype V] [DecidableEq U] {h C : ℕ}
  {D : Design V h}

/-- The maximum-index-set property needed for counting old traces. -/
def Ranked (D : Design V h) : Prop :=
  ∀ t : Finset V, (∀ i ∈ t, Disjoint (D.N i) t) →
    t.card ≤ D.S.card ∧ (t.card = D.S.card → D.A t ∨ D.B t)

/-- The extra outer hypotheses are single-layer caps, repeated contacts,
and the size and separation requirements before editing. -/
structure Outer (P : Grouped D U C) where
  extra : Finset U
  slack : extra.card + D.S.card + 4 < P.m
  cover : ∀ x : U, (∀ j, x ∉ P.cls j) → x ∈ extra
  parts : extra ⊆ P.M ∪ P.W ∪ D.S.biUnion P.layer
  repeatCover : ∀ i ∈ D.S, ∀ j, D.home i ∈ D.N j →
    ∀ y ∈ P.layer i, ∃ a ⊆ P.cls j, extra.card + 2 < a.card ∧ ∀ x ∈ a, P.H.adj x y
  oneCap : ∀ i ∈ D.S, ∀ s : Finset U, P.H.Free s → s ⊆ P.M ∪ P.layer i → s.card ≤ P.k
  markerCap : ∀ s : Finset U, P.H.Free s → s ⊆ P.M ∪ P.W → s.card ≤ P.W.card

namespace Grouped
variable (P : Grouped D U C)

def indices (s : Finset U) : Finset V := by
  classical
  exact univ.filter (fun i => ∃ u ∈ s, u ∈ P.cls i)

theorem mem_indices {s : Finset U} {i : V} :
    i ∈ P.indices s ↔ ∃ u ∈ s, u ∈ P.cls i := by
  classical
  simp [indices]

/-- Counts all large independent traces, including nonextendible ones. -/
def TraceBound : Prop :=
  ∀ s : Finset U, P.H.Free s → C ≤ s.card + 2 →
    let t := P.indices s
    let b := (t.biUnion P.cls \ s).card
    (D.A t ∧ s.card + b ≤ C) ∨ (D.B t ∧ s.card + b + 1 ≤ C)

end Grouped
end Price58
