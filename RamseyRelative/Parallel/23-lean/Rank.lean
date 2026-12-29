import Obstruction

/-! Exact ranks for predicates counted by a finite enumeration. -/

namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct

variable {α : Type} {d : Enumeration α} {J : α → α → Prop}
    {P R : α → Prop} {k : Nat}

private theorem weight_empty (xs : List α) : weight (fun _ => False) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

/-- Extend the subset by a fresh element at each successor rank.
If none existed, monotonicity would bound the whole set by the old rank. -/
theorem extract_rank (I : α → Prop) (le : k ≤ d.card I) :
    ∃ S, Inside S I ∧ d.card S = k := by
  induction k with
  | zero => exact ⟨fun _ => False, fun _ h => h.elim, weight_empty d.labels⟩
  | succ k ih =>
    obtain ⟨S, sub, sz⟩ := ih (Nat.le_of_succ_le le)
    have fresh : ∃ x, I x ∧ ¬ S x := by
      apply Classical.byContradiction
      intro none
      have rev : Inside I S := by
        intro x hx
        exact Classical.byContradiction (fun nx => none ⟨x, hx, nx⟩)
      have bound := d.mono I S rev
      omega
    obtain ⟨x, hx, nx⟩ := fresh
    refine ⟨DegreeThree.Insert x S, ?_, ?_⟩
    · intro y hy
      rcases hy with rfl | sy
      · exact hx
      · exact sub y sy
    · rw [d.counts x S nx, sz]

/-- Hitting every independent set of exact size k is equivalent to a
strict bound on every independent set avoiding the row, even for k = 0. -/
theorem hits_iff :
    Hits J d.card k P R ↔
      ∀ I, Inside I P → Independent J I → Apart I R → d.card I < k := by
  constructor
  · intro hit I sub ind away
    apply Nat.lt_of_not_ge
    intro le
    obtain ⟨S, si, sz⟩ := extract_rank I le
    obtain ⟨x, sx, rx⟩ := hit S (fun i hi => sub i (si i hi))
      (fun i j hi hj => ind i j (si i hi) (si j hj)) sz
    exact away x (si x sx) rx
  · intro bound I sub ind sz
    apply Classical.byContradiction
    intro miss
    have lt := bound I sub ind (fun i hi ri => miss ⟨i, hi, ri⟩)
    omega

end Erdos151.RamseyRelative.Repair
