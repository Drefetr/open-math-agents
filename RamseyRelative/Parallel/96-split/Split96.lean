/- Standalone local part of the restoration argument. -/
namespace Erdos151.RamseyRelative.Split96

/-- A spoke blocks its endpoint when present and without a row witness. -/
def Blocks (a s : Prop) : Prop := a ∧ ¬s

/-- Exact binary test for a supported old pair at one copy.
    The variables s,t stand for disjunctions of row-neighbour incidences. -/
theorem link_iff (a b s t : Prop) :
    ((a ∧ b) ∨ Blocks a s ∨ Blocks b t) ↔
      (a ∨ b) ∧ (s → b) ∧ (t → a) := by
  unfold Blocks
  grind

/-- Exact distributed common-tip clauses for two compatible copies. -/
theorem tip_iff (a b s t : Prop) :
    (Blocks a s ∨ Blocks b t) ↔
      (a ∨ b) ∧ (a ∨ ¬t) ∧ (¬s ∨ b) ∧ (¬s ∨ ¬t) := by
  unfold Blocks
  grind

/-- Membership propagates along any two-edge walk of an all-edge link. -/
theorem two_steps {V : Type} {E : V → V → Prop} {A : V → Prop}
    (test : ∀ u v, E u v → (A u ∧ A v) ∨
      Blocks (A u) (∃ w, E u w ∧ A w) ∨ Blocks (A v) (∃ w, E v w ∧ A w))
    {w u v : V} (huw : E u w) (huv : E u v) (hw : A w) : A v := by
  rcases test u v huv with h | h | h
  · exact h.2
  · exact (h.2 ⟨w,huw,hw⟩).elim
  · exact h.1

theorem rank_bound {old sites k q : Nat} (restore : old + k ≤ q)
    (packing : sites ≤ k + 1) : old + sites ≤ q + 1 := by omega

/-- Order arithmetic including the one-point strictness. -/
theorem charge {m lower rest L x t : Nat} (count : rest + L + x + t = m + 1)
    (comparison : rest + 2*t + 2 ≤ lower) (mono : lower ≤ m) :
    1 + (m - lower) + t + 2 ≤ L + x := by omega

end Erdos151.RamseyRelative.Split96

open Erdos151.RamseyRelative.Split96
#print axioms link_iff
#print axioms tip_iff
#print axioms two_steps
#print axioms rank_bound
#print axioms charge
