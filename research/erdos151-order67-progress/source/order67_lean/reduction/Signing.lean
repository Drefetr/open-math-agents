import order67_lean.reduction.Basic

/-! Sign support belongs to a specified graph B. In particular, when we restrict to
Q ⊆ B, we test mixing on Q triangles without assuming that all signs belong to Q. -/

namespace Erdos151.Order67.Reduction

variable {V : Type} {B Q : Graph V}

abbrev Sign (V : Type) := V → V → Option Bool

def SymmetricSign (s : Sign V) : Prop := ∀ x y, s x y = s y x

def Has (s : Sign V) (b : Bool) (x y z : V) : Prop :=
  s x y = some b ∨ s y z = some b ∨ s z x = some b

def Mixed (B : Graph V) (s : Sign V) : Prop :=
  ∀ x y z, Tri B x y z → (Has s false x y z ↔ Has s true x y z)

structure Admissible (B : Graph V) (s : Sign V) : Prop where
  symm : SymmetricSign s
  support : ∀ ⦃x y b⦄, s x y = some b → B.adj x y
  mixed : Mixed B s
  nonempty : ∃ x y b, s x y = some b

def NoSigning (G : Graph V) : Prop := ∀ s, ¬ Admissible (marked G) s

variable {s : Sign V}

def unsigned (Q : Graph V) (s : Sign V) (hs : SymmetricSign s) : Graph V where
  adj x y := Q.adj x y ∧ s x y = none
  symm := fun {x y} e => ⟨Q.symm e.1,(hs y x).trans e.2⟩
  loopless := fun x h => Q.loopless x h.1

def extend (s : Sign V) (c : V → V → Bool) (x y : V) : Bool :=
  (s x y).getD (c x y)

private theorem colour_on_triangle {c : V → V → Bool} {x y z : V} {b : Bool}
    (a : extend s c x y = extend s c y z)
    (d : extend s c y z = extend s c z x)
    (h : Has s b x y z) : extend s c x y = b := by
  rcases h with h|h|h
  · simp [extend,h]
  · rw [a]; simp [extend,h]
  · rw [a,d]; simp [extend,h]

/-- Unsigned edges keep their colour. Signed edges take the prescribed colour. -/
theorem extend_good (hs : SymmetricSign s) (mix : Mixed Q s) {c : V → V → Bool}
    (hc : Good (unsigned Q s hs) c) : Good Q (extend s c) := by
  refine ⟨fun x y => by simp only [extend,hs x y,hc.1 x y],?_⟩
  intro x y z xy yz zx mono
  have h := mix x y z ⟨xy,yz,zx⟩
  have absent (b : Bool) (p : Has s b x y z) : False := by
    have both : Has s false x y z ∧ Has s true x y z := by
      cases b
      · exact ⟨p,h.mp p⟩
      · exact ⟨h.mpr p,p⟩
    have bad := (colour_on_triangle mono.1 mono.2 both.1).symm.trans
      (colour_on_triangle mono.1 mono.2 both.2)
    contradiction
  have noneOf {a : Option Bool} (f : ∀ b, a = some b → Has s b x y z) : a = none := by
    cases a with
    | none => rfl
    | some b => exact False.elim (absent b (f b rfl))
  have i : s x y = none := noneOf (fun _ e => Or.inl e)
  have j : s y z = none := noneOf (fun _ e => Or.inr (Or.inl e))
  have k : s z x = none := noneOf (fun _ e => Or.inr (Or.inr e))
  apply hc.2 x y z ⟨xy,i⟩ ⟨yz,j⟩ ⟨zx,k⟩
  simpa only [extend,i,j,k,Option.getD] using mono

/-- The proof uses only the triangles of Q, with no ambient re-labelling. -/
theorem Minimal.avoids (m : Minimal Q) (le : Sub Q B) (a : Admissible B s)
    {x y : V} (e : Q.adj x y) : s x y = none := by
  apply Classical.byContradiction
  intro touched
  obtain ⟨c,hc⟩ := m.2 (unsigned Q s a.symm) (fun _ _ h => h.1)
    (fun rev => touched (rev e).2)
  exact m.1 ⟨_,extend_good a.symm (fun i j k t => a.mixed i j k (t.mono le)) hc⟩

end Erdos151.Order67.Reduction
