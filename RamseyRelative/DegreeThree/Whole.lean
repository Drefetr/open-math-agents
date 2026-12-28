import Candidates

/-!
An independent transversal on the entire old side. The host witnesses
for marking may be outside F. No degree, criticality or exact Ramsey
difference hypothesis is used.
-/

namespace Erdos151.RamseyRelative.DegreeThree

variable {V : Type} {G H : V → V → Prop} {F R B : V → Prop}
  {v : V} {m : (V → Prop) → Nat} {b : Nat}

theorem whole_candidate (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ S, Safe G S → m S ≤ b + 1)
    (fv : F v) (marked : ∀ x, F x → G v x → Marked G v x)
    (cover : ∀ x, F x → G v x → R x ∨ B x)
    (ri : Independent G R) (bi : Independent G B)
    (bf : Inside B F) (blue : ∀ x, B x → ¬ H v x) :
    Candidate H m (b + 1) F (Insert v B) := by
  have inside : Inside (Insert v B) F := by
    intro x hx
    cases hx with
    | inl e =>
      subst x
      exact fv
    | inr bx => exact bf x bx
  have old : Independent H B :=
    fun x y bx by' e => bi x y bx by' (side.sub x y (bf x bx) (bf y by') e)
  have irr : ¬ H v v := fun e => g.irr v (side.sub v v fv fv e)
  refine ⟨inside, ind_insert side.symm v irr old blue, ?_⟩
  intro S sf ind eq
  apply Classical.byContradiction
  intro miss
  have fresh : ¬ S v := fun sv => miss ⟨v, sv, Or.inl rfl⟩
  have red (x : V) (sx : S x) (vx : G v x) : R x := by
    cases cover x (sf x sx) vx with
    | inl rx => exact rx
    | inr bx => exact False.elim (miss ⟨x, sx, Or.inr bx⟩)
  have safe : Safe G (Insert v S) := by
    apply safe_insert g v (side_safe side sf ind)
    · exact fun x sx => marked x (sf x sx)
    · exact fun x y sx sy vx vy => ri x y (red x sx vx) (red y sy vy)
  have ub := cap _ safe
  rw [count v S fresh, eq] at ub
  omega

#print axioms whole_candidate

end Erdos151.RamseyRelative.DegreeThree
