import order67_lean.highcompletion.HighCompletion

/-! Unrestricted completion really can change the high count. This test
concerns admissible steps, independently of the safe-set cap. -/
namespace Erdos151.Order67.HighCompletion.Boundary
open Reduction Exterior41

/-- A centre exactly one bare edge short of being high. -/
private def star : Host where
  adj x y := (x = 0 ∧ y ≠ 0 ∧ y.val ≤ 5) ∨ (y = 0 ∧ x ≠ 0 ∧ x.val ≤ 5)
  symm := Or.symm
  loopless := fun _ => fun
    | .inl h => h.2.1 h.1
    | .inr h => h.2.1 h.1

private theorem centre : bareDegree star 0 = 5 := by
  have row : Bare star 0 = (fun v : V => v ≠ 0 ∧ v.val ≤ 5) := by
    funext v
    apply propext
    constructor
    · rintro ⟨e, _⟩
      exact (e.resolve_right (fun h => h.2.1 rfl)).2
    · intro a
      refine ⟨.inl ⟨rfl, a⟩, ?_⟩
      rintro ⟨z, e, f⟩
      have nz := (e.resolve_left (fun h => h.2.1 rfl)).2.1
      exact f.elim (fun h => nz h.1) (fun h => a.1 h.1)
  unfold bareDegree
  rw [row]
  apply count_eq_length [1, 2, 3, 4, 5] (by decide)
  intro i
  simp only [List.mem_cons, List.not_mem_nil, or_false, Ne, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  omega

private theorem low (v : V) : ¬ high star v := by
  unfold high
  by_cases h : v = 0
  · rw [h, centre]
    decide
  · have le : bareDegree star v ≤ count (fun x => x = (0 : V)) :=
      count_mono (fun _ e => (e.1.resolve_left fun b => h b.1).1)
    rw [count_singleton] at le
    omega

private theorem gap : Gap star 0 6 := by
  refine ⟨by decide, by simp [star] <;> decide, ?_⟩
  rintro ⟨v, _, e⟩
  simp [star] at e
  exact (by decide : ¬ (6 : V).val ≤ 5) e.2

theorem unrestricted_changes_count :
    ∃ (G : Host) (x y : V) (p : Gap G x y), HighClosed G ∧ ¬ Complete G ∧
      ¬ Reach G p.fill ∧ highCount G < highCount p.fill := by
  refine ⟨star, 0, 6, gap, fun i _ hi => (low i hi).elim,
    fun c => gap.apart (c 0 6 gap.ne gap.missing), ?_, ?_⟩
  · exact fun r => low 0 (r.new_edge gap.fill_bare.1 gap.missing).1
  · have inc : bareDegree star 0 < bareDegree gap.fill 0 :=
      count_lt (fun _ b => gap.keep_bare b) gap.fill_bare (fun b => gap.missing b.1)
    rw [centre] at inc
    exact count_lt (fun _ h => high_mono (fun _ _ b => gap.keep_bare b) h) inc (low 0)

end Erdos151.Order67.HighCompletion.Boundary
