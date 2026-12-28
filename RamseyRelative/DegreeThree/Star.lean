import Candidates

/-!
Single-neighbourhood certificates for a marked spoke vw. The old graph
is the restriction of H to T. Use the same ambient graph, marking and
cap as Candidates.lean. No finite search or endpoint assumptions.
-/

namespace Erdos151.RamseyRelative.DegreeThree

variable {V : Type} {G H : V → V → Prop} {F T X : V → Prop}
  {v w : V} {m : (V → Prop) → Nat} {b : Nat}

/-- The allowed support Y is the full host neighbourhood of w inside T. -/
abbrev StarLink (G : V → V → Prop) (T : V → Prop) (w u : V) : Prop :=
  T u ∧ G w u

/-- The two forced subsets and the uncovered-colour edge clauses. -/
structure StarRules (G H : V → V → Prop) (T : V → Prop)
    (v w : V) (X : V → Prop) : Prop where
  common : ∀ u, StarLink G T w u → G v u → X u
  bare : ∀ u, StarLink G T w u → ¬ Marked G w u → X u
  cover : ∀ u t, StarLink G T w u → StarLink G T w t →
    G u t → ¬ H u t → X u ∨ X t

/-- Universal safety extension. This tests all residual independent
    sets, whereas the hitting conclusion alone only tests the top size. -/
def StarSafe (G H : V → V → Prop) (T : V → Prop)
    (v w : V) (X : V → Prop) : Prop :=
  ∀ S, Inside S T → Independent H S → Apart S X →
    Safe G (Insert v (Insert w S))

theorem star_safe (g : Host G) (side : Side G H F)
    (sub : Inside T F) (fv : F v) (vw : Marked G v w)
    (away : ∀ u, T u → ¬ H v u) (rules : StarRules G H T v w X) :
    StarSafe G H T v w X := by
  intro S st ind miss
  have sf : Inside S F := fun u su => sub u (st u su)
  have vf : Inside (Insert v S) F := by
    intro u hu
    cases hu with
    | inl eq =>
      subst u
      exact fv
    | inr su => exact sf u su
  have irr : ¬ H v v := fun e => g.irr v (side.sub v v fv fv e)
  have vi := ind_insert side.symm v irr ind (fun u su => away u (st u su))
  have vs := side_safe side vf vi
  refine safe_pair g v w (side_safe side sf ind) (fun _ => vw) ?_ ?_ ?_ ?_ ?_
  · exact fun u su => vs.1 v u (Or.inl rfl) (Or.inr su)
  · intro u su wu
    apply Classical.byContradiction
    intro bare
    exact miss u su (rules.bare u ⟨st u su, wu⟩ bare)
  · intro u t su st' vu vt ut
    exact vs.2 v u t (Or.inl rfl) (Or.inr su) (Or.inr st') vu ut (g.symm v t vt)
  · intro u t su st' wu wt ut
    have clause := rules.cover u t ⟨st u su, wu⟩ ⟨st t st', wt⟩ ut (ind u t su st')
    exact Or.elim clause (miss u su) (miss t st')
  · intro u su _ vu wu
    exact miss u su (rules.common u ⟨st u su, wu⟩ vu)

/-- Necessity needs just singleton and two-element tests. -/
theorem rules_of_star_safe (g : Host G) (side : Side G H F)
    (sub : Inside T F) (vw : G v w) (safe : StarSafe G H T v w X) :
    StarRules G H T v w X := by
  have irr (u : V) (tu : T u) : ¬ H u u :=
    fun e => g.irr u (side.sub u u (sub u tu) (sub u tu) e)
  have singleton (u : V) (tu : T u) (miss : ¬ X u) :
      Safe G (Insert v (Insert w (fun a => a = u))) := by
    apply safe (fun a => a = u)
    · intro a ha
      subst a
      exact tu
    · intro a c ha hc
      subst a
      subst c
      exact irr u tu
    · intro a ha
      subst a
      exact miss
  constructor
  · intro u link vu
    apply Classical.byContradiction
    intro miss
    have h := singleton u link.1 miss
    exact h.2 v w u (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      vw link.2 (g.symm v u vu)
  · intro u link bare
    apply Classical.byContradiction
    intro miss
    have h := singleton u link.1 miss
    exact bare (h.1 w u (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) link.2)
  · intro u t lu lt ut missing
    apply Classical.byContradiction
    intro neither
    let S : V → Prop := fun a => a = u ∨ a = t
    have st : Inside S T := by
      intro a ha
      cases ha with
      | inl e =>
        subst a
        exact lu.1
      | inr e =>
        subst a
        exact lt.1
    have ind : Independent H S := by
      intro a c ha hc
      cases ha with
      | inl e =>
        subst a
        cases hc with
        | inl f =>
          subst c
          exact irr u lu.1
        | inr f =>
          subst c
          exact missing
      | inr e =>
        subst a
        cases hc with
        | inl f =>
          subst c
          exact fun h => missing (side.symm t u h)
        | inr f =>
          subst c
          exact irr t lt.1
    have miss : Apart S X := by
      intro a ha xa
      cases ha with
      | inl e =>
        subst a
        exact neither (Or.inl xa)
      | inr e =>
        subst a
        exact neither (Or.inr xa)
    have h := safe S st ind miss
    exact h.2 w u t (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      lu.2 ut (g.symm w t lt.2)

theorem star_safe_iff (g : Host G) (side : Side G H F)
    (sub : Inside T F) (fv : F v) (vw : Marked G v w)
    (away : ∀ u, T u → ¬ H v u) :
    StarSafe G H T v w X ↔ StarRules G H T v w X :=
  ⟨rules_of_star_safe g side sub vw.1, star_safe g side sub fv vw away⟩

theorem star_hits (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (fv : F v) (tv : ¬ T v) (tw : ¬ T w)
    (vw : Marked G v w) (away : ∀ u, T u → ¬ H v u)
    (rules : StarRules G H T v w X) :
    Hits H m b T X := by
  intro S st ind eq
  apply Classical.byContradiction
  intro avoid
  have miss : Apart S X := fun u su xu => avoid ⟨u, su, xu⟩
  have enlarged := star_safe g side sub fv vw away rules S st ind miss
  have ne : v ≠ w := by
    intro e
    subst w
    exact g.irr v vw.1
  exact pair_impossible count cap v w ne (fun h => tv (st v h))
    (fun h => tw (st w h)) eq enlarged

theorem star_candidate (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (fv : F v) (tv : ¬ T v)
    (vw : Marked G v w) (hw : H v w) (away : ∀ u, T u → ¬ H v u)
    (support : Inside X (StarLink G T w)) (rules : StarRules G H T v w X)
    (ind : Independent H X) :
    Candidate H m b T X := by
  have tw : ¬ T w := fun h => away w h hw
  exact ⟨fun u xu => (support u xu).1, ind,
    star_hits g side count cap sub fv tv tw vw away rules⟩

/-- The original spoke set always satisfies the three covering rules.
    Its independence still needs a separate check. -/
theorem original_rules (g : Host G) (side : Side G H F) (sub : Inside T F)
    (fw : F w) (v : V) :
    StarRules G H T v w (SpokeSet G H T v w) := by
  constructor
  · exact fun _ h e => ⟨h.1, Or.inr ⟨e, h.2⟩⟩
  · intro u h bare
    exact ⟨h.1, Or.inl (side.bare w u fw (sub u h.1) h.2 bare)⟩
  · intro u t lu lt ut absent
    cases side.split w u t fw (sub u lu.1) (sub t lt.1) lu.2 ut (g.symm w t lt.2) with
    | inl wu => exact Or.inl ⟨lu.1, Or.inl wu⟩
    | inr rest =>
      cases rest with
      | inl e => exact False.elim (absent e)
      | inr tw => exact Or.inr ⟨lt.1, Or.inl (side.symm t w tw)⟩

theorem star_repair {B : V → Prop} (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (fv : F v) (tv : ¬ T v)
    (vw : Marked G v w) (hw : H v w) (away : ∀ u, T u → ¬ H v u)
    (support : Inside X (StarLink G T w)) (rules : StarRules G H T v w X)
    (ind : Independent H X) (other : Candidate H m b T B) (ne : X ≠ B) :
    ∃ P Q R D Z, Repair H m b T P Q R D Z := by
  have fresh := star_candidate g side count cap sub fv tv vw hw away support rules ind
  have old := residual_cap g side count cap sub v fv tv away
  exact two_completions g side sub count old X B fresh other ne

#print axioms star_safe_iff
#print axioms star_hits
#print axioms star_candidate
#print axioms original_rules
#print axioms star_repair

end Erdos151.RamseyRelative.DegreeThree
