import Std

/- A standalone proof candidate, independent of every endpoint.
   This file has not been kernel-replayed in the research workspace.

   A graph relation is capped when it has no independent injection of
   Fin (C+1). The proof only needs symmetry and irreflexivity of the
   old graph. Triangle-freeness of the edited graph is a separate test. -/

namespace Erdos151.RamseyRelative

def Inj {I V : Type} (f : I → V) : Prop :=
  ∀ i j, f i = f j → i = j

def Cap {V : Type} (R : V → V → Prop) (C : Nat) : Prop :=
  ∀ f : Fin (C + 1) → V, Inj f → (∀ i j, ¬ R (f i) (f j)) → False

variable {V W : Type} {G : V → V → Prop}
  {K : Sum V W → Sum V W → Prop} {a : W → Bool → V}

structure Completion (G : V → V → Prop) (K : Sum V W → Sum V W → Prop)
    (a : W → Bool → V) : Prop where
  old : ∀ x y, G x y → K (.inl x) (.inl y)
  disjoint : ∀ i j b c, a i b = a j c → i = j
  spoke : ∀ i b, K (.inr i) (.inl (a i b))
  cross : ∀ i x y, G (a i false) x → G (a i true) y → K (.inl x) (.inl y)
  conflict : ∀ i j b c, i ≠ j → G (a i b) (a j c) → K (.inr i) (.inr j)

theorem completion_cap {C : Nat} (symm : ∀ x y, G x y → G y x)
    (irr : ∀ x, ¬ G x x) (ed : Completion G K a) (bound : Cap G C) :
    Cap K C := by
  classical
  intro f inj indep
  let S : Sum V W → Prop := fun v => ∃ i, f i = v
  have free : ∀ u v, S u → S v → ¬ K u v := by
    intro u v hu hv
    obtain ⟨i, rfl⟩ := hu
    obtain ⟨j, rfl⟩ := hv
    exact indep i j
  let isFreeAt : W → Bool → Prop :=
    fun w b => ∀ x, S (.inl x) → ¬ G (a w b) x
  let pick : W → Bool := fun w => if isFreeAt w false then false else true
  have ok (w : W) : isFreeAt w (pick w) := by
    by_cases h : isFreeAt w false
    · rw [show pick w = false from if_pos h]
      exact h
    · have ht : isFreeAt w true := by
        intro y hy ey
        apply h
        intro x hx ex
        exact free _ _ hx hy (ed.cross w x y ex ey)
      rw [show pick w = true from if_neg h]
      exact ht
  let restore : Sum V W → V := Sum.elim (fun x => x) (fun w => a w (pick w))
  have distinct (u v : Sum V W) (hu : S u) (hv : S v) :
      restore u = restore v → u = v := by
    cases u with
    | inl x =>
      cases v with
      | inl y =>
        intro eq
        exact congrArg Sum.inl (show x = y from eq)
      | inr w =>
        intro eq
        have e : x = a w (pick w) := eq
        subst x
        exact False.elim (free _ _ hv hu (ed.spoke w (pick w)))
    | inr w =>
      cases v with
      | inl y =>
        intro eq
        have e : a w (pick w) = y := eq
        subst y
        exact False.elim (free _ _ hu hv (ed.spoke w (pick w)))
      | inr z =>
        intro eq
        exact congrArg Sum.inr (ed.disjoint w z (pick w) (pick z) eq)
  have safe (u v : Sum V W) (hu : S u) (hv : S v) :
      ¬ G (restore u) (restore v) := by
    intro e
    cases u with
    | inl x =>
      cases v with
      | inl y => exact free _ _ hu hv (ed.old x y e)
      | inr w => exact ok w x hu (symm _ _ e)
    | inr w =>
      cases v with
      | inl y => exact ok w y hv e
      | inr z =>
        by_cases h : w = z
        · subst z
          exact irr _ e
        · exact free _ _ hu hv (ed.conflict w z (pick w) (pick z) h e)
  have mem (i : Fin (C+1)) : S (f i) := ⟨i, rfl⟩
  apply bound (fun i => restore (f i))
  · intro i j e
    exact inj i j (distinct _ _ (mem i) (mem j) e)
  · intro i j
    exact safe _ _ (mem i) (mem j)

#print axioms completion_cap
end Erdos151.RamseyRelative
