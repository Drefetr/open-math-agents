import Block

/-! Circulants on finite cyclic groups. A cap test only needs to consider
independent sets containing zero. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple

def circulant {n : Nat} (D : Fin n → Bool) (x y : Fin n) : Prop :=
  D (y - x) = true

variable {n : Nat} [NeZero n] {D : Fin n → Bool}

private theorem shift_back (x a : Fin n) : x - a + a = x := by
  rw [Fin.sub_eq_add_neg, Lean.Grind.Fin.add_assoc, Lean.Grind.Fin.neg_add_cancel, Fin.add_zero]

private theorem chain_diff (x y z : Fin n) : (z - y) + (y - x) = z - x := by
  rw [Fin.sub_eq_add_neg y x, ← Lean.Grind.Fin.add_assoc, shift_back, Fin.sub_eq_add_neg]

private theorem reverse_diff (x y : Fin n) : -(x - y) = y - x := by
  calc
    -(x - y) = -(x - y) + ((x - y) + (y - x)) := by
      rw [chain_diff, Fin.sub_self, Fin.add_zero]
    _ = y - x := by
      rw [← Lean.Grind.Fin.add_assoc, Lean.Grind.Fin.neg_add_cancel, Fin.zero_add]

theorem circulant_shape (loop : D 0 = false) (neg : ∀ a, D a = D (-a))
    (sum : ∀ a b, D a = true → D b = true → D (a+b) = false) :
    Host (circulant D) ∧ TriangleFreeOn (circulant D) allV := by
  have sym (x y : Fin n) (e : circulant D x y) : circulant D y x := by
    unfold circulant
    rw [neg, reverse_diff]
    exact e
  refine ⟨⟨sym, ?_⟩, ?_⟩
  · intro x
    simp [circulant, loop]
  · intro x y z _ _ _ xy yz zx
    have no := sum (z - y) (y - x) yz xy
    rw [chain_diff] at no
    exact Bool.false_ne_true (no.symm.trans (sym z x zx))

theorem translate_zero {q : Nat}
    (bound : ∀ I, Independent (circulant D) I → I 0 → (indices n).card I ≤ q) :
    Capped (circulant D) (indices n).card q allV := by
  intro I _ ind
  by_cases hit : ∃ a, I a
  · obtain ⟨a, ia⟩ := hit
    let f := fun x => x - a
    have inj : Function.Injective f := by
      intro x y eq
      exact (shift_back x a).symm.trans ((congrArg (· + a) eq).trans (shift_back y a))
    have adj (x y : Fin n) : circulant D x y ↔ circulant D (f x) (f y) := by
      change D (y - x) = true ↔ D ((y - a) - (x - a)) = true
      rw [Fin.sub_eq_add_neg (y - a), reverse_diff, chain_diff]
    rw [← card_image (indices n) (indices n) inj I]
    exact bound _ ((independent_image adj I).mpr ind) ⟨a, ia, Fin.sub_self⟩
  · have empty := (indices n).mono I (fun _ => False) (fun x ix => hit ⟨x, ix⟩)
    rw [card_empty] at empty
    exact Nat.le_trans empty (Nat.zero_le _)

end Erdos151.RamseyRelative.Gap
