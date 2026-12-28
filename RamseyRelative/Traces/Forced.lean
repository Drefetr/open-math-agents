import Std

/- Isolated proof draft. No imports into the numerical endpoints.
   size and mass are arbitrary size functions, to be instantiated
   by cardinality on a finite graph. The two-shore predicate states
   the cap directly, without relying on a particular disjoint sum API.
   Triangle-freeness within shores and disjointness at adjacent new
   vertices are separate checks. -/

namespace Erdos151.RamseyRelative.Forced

variable {V W : Type}

def Independent (H : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ u v, S u → S v → ¬ H u v

def Covered (A : W → V → Prop) (u v : V) : Prop :=
  ∃ x, A x u ∧ A x v

def Remaining (H : V → V → Prop) (A : W → V → Prop) (u v : V) : Prop :=
  H u v ∧ ¬ Covered A u v

def Valid (H K : V → V → Prop) (A : W → V → Prop) : Prop :=
  ∀ u v, K u v → H u v ∧ ¬ Covered A u v

def Avoid (A : W → V → Prop) (S : V → Prop) (T : W → Prop) : Prop :=
  ∀ x u, T x → S u → ¬ A x u

def Fits (K : V → V → Prop) (J : W → W → Prop) (A : W → V → Prop)
    (size : (V → Prop) → Nat) (mass : (W → Prop) → Nat) (C : Nat) : Prop :=
  ∀ S T, Independent K S → Independent J T → Avoid A S T →
    size S + mass T ≤ C

theorem batch_iff (H : V → V → Prop) (J : W → W → Prop)
    (A : W → V → Prop) (size : (V → Prop) → Nat)
    (mass : (W → Prop) → Nat) (C : Nat) :
    (∃ K, Valid H K A ∧ Fits K J A size mass C) ↔
    ∀ S T, (∀ u v, S u → S v → H u v → Covered A u v) →
      Independent J T → Avoid A S T → size S + mass T ≤ C := by
  classical
  constructor
  · intro h S T covered ind avoid
    obtain ⟨K, valid, bound⟩ := h
    refine bound S T ?_ ind avoid
    intro u v hu hv e
    obtain ⟨old, keep⟩ := valid u v e
    exact keep (covered u v hu hv old)
  · intro rule
    refine ⟨Remaining H A, fun _ _ e => e, ?_⟩
    intro S T old ind avoid
    refine rule S T ?_ ind avoid
    intro u v hu hv e
    apply Classical.byContradiction
    intro keep
    exact old u v hu hv ⟨e, keep⟩

def Trim (H : V → V → Prop) (A : V → Prop) (u v : V) : Prop :=
  H u v ∧ ¬ (A u ∧ A v)

def StarFits (H : V → V → Prop) (A : V → Prop)
    (size : (V → Prop) → Nat) (C : Nat) : Prop :=
  ∀ S, Independent (Trim H A) S →
    size S ≤ C ∧ ((∀ u, S u → ¬ A u) → size S + 1 ≤ C)

theorem star_iff (H : V → V → Prop) (A : V → Prop)
    (size : (V → Prop) → Nat) (C : Nat)
    (cap : ∀ S, Independent H S → size S ≤ C) :
    StarFits H A size C ↔
    (∀ S, Independent H S → size S = C → ∃ u, S u ∧ A u) ∧
    (∀ S, C < size S → ∃ u v, S u ∧ S v ∧ H u v ∧ ¬ (A u ∧ A v)) := by
  classical
  constructor
  · intro fits
    constructor
    · intro S old eq
      have ind : Independent (Trim H A) S :=
        fun u v hu hv e => old u v hu hv e.1
      apply Classical.byContradiction
      intro miss
      have lt := (fits S ind).2 (fun u hu ha => miss ⟨u, hu, ha⟩)
      omega
    · intro S big
      apply Classical.byContradiction
      intro none
      have ind : Independent (Trim H A) S :=
        fun u v hu hv e => none ⟨u, v, hu, hv, e.1, e.2⟩
      exact (Nat.not_lt_of_ge (fits S ind).1) big
  · intro h S ind
    obtain ⟨hit, block⟩ := h
    constructor
    · by_cases le : size S ≤ C
      · exact le
      · obtain ⟨u, v, hu, hv, e, keep⟩ := block S (by omega)
        exact False.elim (ind u v hu hv ⟨e, keep⟩)
    · intro miss
      have old : Independent H S :=
        fun u v hu hv e => ind u v hu hv ⟨e, fun pair => miss u hu pair.1⟩
      have le := cap S old
      by_cases eq : size S = C
      · obtain ⟨u, hu, ha⟩ := hit S old eq
        exact False.elim (miss u hu ha)
      · omega

#print axioms batch_iff
#print axioms star_iff
end Erdos151.RamseyRelative.Forced
