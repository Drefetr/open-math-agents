import Mathlib.Data.Finset.Card

/-!
Sparse missed-copy bounds entailed by the existing unrestricted all-leaf
formula. Contacted and missed physical copies partition the nonempty lows.
The native formula already bounds their total by 53. These lemmas justify
adding the smaller missed-copy counters without replacing any original bound.
-/

namespace Erdos151.Order67.ResidualCardinality

open Finset

/-- A lower bound on contacted copies and an upper bound on their joint
population give the corresponding upper bound on missed copies. -/
theorem missed_le_residual_bound {total contacted missed residual : ℕ}
    (hTotal : contacted + missed ≤ total)
    (hContact : total - residual ≤ contacted) : missed ≤ residual := by
  omega

/-- The strict residual branch has one fewer possible missed copy. -/
theorem missed_lt_residual_of_strict_contact {total contacted missed residual : ℕ}
    (hTotal : contacted + missed ≤ total)
    (hContact : total + 1 - residual ≤ contacted) : missed + 1 ≤ residual := by
  omega

/-- Guarding the original contact inequality guards the entailed sparse cap
by exactly the same proposition; the guard's semantics are not changed. -/
theorem guarded_missed_le {guard : Prop} {total contacted missed residual : ℕ}
    (hTotal : contacted + missed ≤ total)
    (hContact : guard → total + 1 - residual ≤ contacted) :
    guard → missed ≤ residual - 1 := by
  intro hGuard
  have h := missed_lt_residual_of_strict_contact hTotal (hContact hGuard)
  omega

/-- The arithmetic applies to actual disjoint sets of physical copies, after
an arbitrary Boolean selection of the copies. -/
theorem selected_missed_le {V : Type*} [DecidableEq V]
    (contacted missed : Finset V) (selected : V → Bool)
    (hDisjoint : Disjoint contacted missed) {total residual : ℕ}
    (hTotal : ((contacted ∪ missed).filter fun v => selected v = true).card ≤ total)
    (hContact : total - residual ≤ (contacted.filter fun v => selected v = true).card) :
    (missed.filter fun v => selected v = true).card ≤ residual := by
  have hSeparated : Disjoint
      (contacted.filter fun v => selected v = true)
      (missed.filter fun v => selected v = true) :=
    hDisjoint.mono (filter_subset _ _) (filter_subset _ _)
  rw [filter_union, card_union_of_disjoint hSeparated] at hTotal
  exact missed_le_residual_bound hTotal hContact

/-- The same disjoint-copy interpretation proves the guarded, strict cap. -/
theorem selected_missed_le_guarded {V : Type*} [DecidableEq V]
    (contacted missed : Finset V) (selected : V → Bool)
    (hDisjoint : Disjoint contacted missed) {total residual : ℕ} {guard : Prop}
    (hTotal : ((contacted ∪ missed).filter fun v => selected v = true).card ≤ total)
    (hContact : guard →
      total + 1 - residual ≤ (contacted.filter fun v => selected v = true).card) :
    guard → (missed.filter fun v => selected v = true).card ≤ residual - 1 := by
  have hSeparated : Disjoint
      (contacted.filter fun v => selected v = true)
      (missed.filter fun v => selected v = true) :=
    hDisjoint.mono (filter_subset _ _) (filter_subset _ _)
  rw [filter_union, card_union_of_disjoint hSeparated] at hTotal
  exact guarded_missed_le hTotal hContact

end Erdos151.Order67.ResidualCardinality
