import Order67G11CoreSizeEightCheck
import Order67G11CoreSizeSound

/-! A certificate branch may discard a labelling only after certifying
a strict increase and checking a right inverse for its relabelling. -/
namespace Erdos151.Order67.G11Core.Orient.Eight
open SimpleGraph Finset
open scoped Classical

private theorem code_le {a b : V → V → Bool}
    (le : ∀ i j, a i j = true → b i j = true) : code a ≤ code b := by
  have aux (ps : List (V × V)) (x y : Nat) (h : x ≤ y) :
      ps.foldl (fun z p => 2*z+(a p.1 p.2).toNat) x ≤
      ps.foldl (fun z p => 2*z+(b p.1 p.2).toNat) y := by
    induction ps generalizing x y with
    | nil => exact h
    | cons p ps ih =>
      apply ih
      have := le p.1 p.2
      cases ea : a p.1 p.2 <;> cases eb : b p.1 p.2 <;> simp [ea,eb] at * <;> omega
  exact aux pairs 0 0 le_rfl

noncomputable def weight (R : SimpleGraph V) := code (fun i j => decide (R.Adj i j))

def Maximal (R : SimpleGraph V) : Prop :=
  ∀ f : V → V, Function.Surjective f → R.Adj (f 0) (f 1) → R.Adj (f 0) (f 2) →
    R.Adj (f 1) (f 2) → weight (R.comap f) ≤ weight R

variable {R : SimpleGraph V} {yes no : Nat}

private theorem not_greater (mat : Matches R yes no) (best : Maximal R)
    {p q} (improve : greater yes no p q = true) : False := by
  simp only [greater,Bool.and_eq_true,decide_eq_true_eq] at improve
  obtain ⟨⟨⟨⟨inverse,a⟩,b⟩,c⟩,lt⟩ := improve
  have onto : Function.Surjective (perm p) := fun i =>
    ⟨perm q i,beq_iff_eq.mp (List.all_eq_true.mp inverse i (List.mem_finRange i))⟩
  have bound := best (perm p) onto (mat.1 _ _ a) (mat.1 _ _ b) (mat.1 _ _ c)
  apply lt.not_ge
  refine le_trans ?_ (bound.trans ?_)
  · apply code_le
    intro i j h
    exact decide_eq_true (show (R.comap (perm p)).Adj i j from mat.1 _ _ h)
  · apply code_le
    intro i j h
    have e : R.Adj i j := of_decide_eq_true h
    simp [show atBit no i j = false from Bool.eq_false_iff.mpr fun a => mat.2 _ _ a e]

private theorem extend {b : Nat} {i j : V}
    {P : V → V → Prop} (old : ∀ x y, atBit b x y = true → P x y)
    (p : P i j) (q : P j i) : ∀ x y, atBit (put b i j) x y = true → P x y := by
  intro x y h
  simp only [atBit,put,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact old x y h
  · unfold idx at h
    have e : x = i := Fin.ext (by omega)
    have f : y = j := Fin.ext (by omega)
    exact e.symm ▸ f.symm ▸ p
  · unfold idx at h
    have e : x = j := Fin.ext (by omega)
    have f : y = i := Fin.ext (by omega)
    exact e.symm ▸ f.symm ▸ q


private theorem solve (h4 : R.CliqueFree 4) (best : Maximal R) (t : Plan)
    (mat : Matches R yes no) (ok : valid yes no t = true) :
    ∃ w, Valid R w := by
  induction t generalizing yes no with
  | done t => exact check_sound (le_refl 8) h4 t mat ok
  | reject p q => exact (not_greater mat best (p:=p) (q:=q) ok).elim
  | fork i j pos neg ih ik =>
    rw [valid,Bool.and_eq_true] at ok
    by_cases h : R.Adj i j
    · exact ih ⟨extend mat.1 h h.symm,mat.2⟩ ok.1
    · exact ik ⟨mat.1,extend mat.2 h (fun q => h q.symm)⟩ ok.2

theorem canonical_sound (t : Plan) (ok : valid (initial 8) 0 t = true)
    (h4 : R.CliqueFree 4) (best : Maximal R)
    (a : R.Adj 0 1) (b : R.Adj 0 2) (c : R.Adj 1 2) : ∃ w, Valid R w := by
  have nil (i j : V) : atBit 0 i j = false := by simp [atBit]
  apply solve h4 best t _ ok
  exact ⟨extend (extend (extend (by simp [nil]) a a.symm) b b.symm) c c.symm,by simp [nil]⟩

#print axioms canonical_sound
end Erdos151.Order67.G11Core.Orient.Eight
