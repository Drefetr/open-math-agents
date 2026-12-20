import order67_lean.exterior41.Exterior41

namespace Erdos151.Order67.Private41
open Reduction Exterior41

def zone (W I : Set67) (D : V → Set67) (y : V) : Prop :=
  W y ∨ ∃ x, I x ∧ D x y

/-- The comparison restricted to the chosen singles and the bare groups.
The independence test uses an arbitrary subfamily, including the empty one. -/
structure Family (F : Host) (A W : Set67) (D : V → Set67) : Prop where
  tf : ∀ i j k, ¬ Tri F i j k
  dis : ∀ x y, A x → D x y → ¬ W y
  unique : ∀ x x' y, A x → A x' → D x y → D x' y → x = x'
  ind : ∀ x, A x → Independent F (D x)
  small : ∀ x, A x → count (D x) ≤ 5
  bound : ∀ I : Set67, (∀ x, I x → A x) → ∀ S : Set67,
    (∀ y, S y → zone W I D y) → Independent F S → count A + count S ≤ 13 + count I

def Augment (G F : Host) (Y A W : Set67) (D : V → Set67) : Prop :=
  ∀ I : Set67, (∀ x, I x → A x) → ∀ S : Set67,
    (∀ y, S y → zone W I D y) → Independent F S →
      (∀ y, S y → Y y) ∧ Safe G (fun x => (A x ∧ ¬ I x) ∨ S x)

noncomputable def over (A : Set67) (f : V → Int) : Int := total fun x => keep (A x) (f x)
noncomputable def budget (A : Set67) (D : V → Set67) : Int :=
  over A fun x => max 1 (count (D x) : Int)
noncomputable def extra (A : Set67) (D : V → Set67) (k : Int) : Int :=
  over A fun x => max 0 ((count (D x) : Int) - k)

variable {F : Host} {A W : Set67} {D : V → Set67}

theorem Family.base (f : Family F A W D) (S : Set67)
    (sub : ∀ y, S y → W y) (ind : Independent F S) : count A + count S ≤ 13 := by
  have h := f.bound (fun _ => False) (fun _ h => h.elim) S
    (fun y h => .inl (sub y h)) ind
  rw [count_empty (fun _ h => h), Nat.add_zero] at h
  exact h

theorem Family.size (f : Family F A W D) (x : V) (a : A x) :
    count A + count (D x) ≤ 14 := by
  have h := f.bound (fun i => i = x) (fun _ e => e.symm ▸ a) (D x)
    (fun _ h => .inr ⟨x,rfl,h⟩) (f.ind x a)
  rw [count_singleton] at h
  exact h

end Erdos151.Order67.Private41
