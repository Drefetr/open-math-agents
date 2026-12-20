import order67_lean.failure65.Jay
import order67_lean.failure65.Codes

/-! Decode the single padded J representative. Each edge test uses the
same triangular bit index as Realizes, including the reversed pairs. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

namespace Jay

private def link (i j : Fin 11) : Bool :=
  decide (i ≠ j) &&
    (8707579966626880 : Nat).testBit
      (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val)

private def upper (i : Fin 11) := decide (8 ≤ i.val)
private def lower (i : Fin 11) := decide (i.val ≤ 2)
private def middle (i : Fin 11) := decide (5 ≤ i.val ∧ i.val ≤ 7)
private def image (f : Fin 11 → V) (P : Fin 11 → Bool) (x : V) : Prop :=
  ∃ i, P i = true ∧ f i = x

private theorem checks :
    (∀ i, i ≠ 3 → link i (if upper i then 0 else 8)) ∧
    (∀ i, i ≠ 3 → upper i ∨ lower i ∨ middle i ∨ i = 4) ∧
    (∀ i k, upper i → upper k → ¬ link i k) ∧
    (∀ i k, lower i → lower k → ¬ link i k) ∧
    (∀ i k, middle i → middle k → ¬ link i k) ∧
    (∀ i k, upper i → lower k → link i k) ∧
    (∀ i k, upper i → middle k → link i k) ∧
    (∀ i, upper i → link i 4) ∧
    (∀ i k, lower i → middle k → ¬ link i k → i = 0 ∧ k = 7) ∧
    (∀ i, lower i → link i 4 → i = 0) ∧
    (∀ i, middle i → link i 4 → i = 7) ∧
    lower 0 ∧ middle 7 ∧ link 0 4 ∧ link 7 4 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide

end Jay

open Jay

/-- Position 3 is the unique isolate. The subdivision vertex is 4
and the removed edge is between positions 0 and 7. -/
theorem decode_jay {K : Host} {W : Set67} (real : Realizes K W 8707579966626880)
    {v : V} (wv : W v) (iso : ¬ support K v) :
    ∃ A B C b c z, Jay K (fun i => W i ∧ i ≠ v) A B C b c z := by
  obtain ⟨f,inj,mem,adj⟩ := real
  have eq (i k) : K.adj (f i) (f k) ↔ link i k := by
    simp only [link,Bool.and_eq_true,decide_eq_true_eq,adj]
  obtain ⟨live,part,ca,cb,cc,ab,ac,az,bc,zb,zc,bb,mc,bz,cz⟩ := checks
  obtain ⟨i,rfl⟩ := (mem v).mp wv
  have h : i = 3 := by
    apply Classical.byContradiction
    intro ne
    let k : Fin 11 := if upper i then 0 else 8
    exact iso ⟨f k,(eq i k).mpr (live i ne)⟩
  subst i
  refine ⟨image f upper,image f lower,image f middle,f 0,f 7,f 4,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨0,bb,rfl⟩,⟨7,mc,rfl⟩,
    fun e => (by decide : (0 : Fin 11) ≠ 7) (inj 0 7 e),
    (eq 0 4).mpr bz,(eq 7 4).mpr cz⟩
  · rintro x ⟨wx,nx⟩
    obtain ⟨i,rfl⟩ := (mem x).mp wx
    rcases part i (fun h => nx (congrArg f h)) with a|b|c|z
    · exact .inl ⟨i,a,rfl⟩
    · exact .inr (.inl ⟨i,b,rfl⟩)
    · exact .inr (.inr (.inl ⟨i,c,rfl⟩))
    · exact .inr (.inr (.inr (congrArg f z)))
  · rintro _ _ ⟨i,ai,rfl⟩ ⟨k,ak,rfl⟩ e
    exact ca i k ai ak ((eq i k).mp e)
  · rintro _ _ ⟨i,bi,rfl⟩ ⟨k,bk,rfl⟩ e
    exact cb i k bi bk ((eq i k).mp e)
  · rintro _ _ ⟨i,ci,rfl⟩ ⟨k,ck,rfl⟩ e
    exact cc i k ci ck ((eq i k).mp e)
  · rintro _ _ ⟨i,ai,rfl⟩ ⟨k,bk,rfl⟩
    exact (eq i k).mpr (ab i k ai bk)
  · rintro _ _ ⟨i,ai,rfl⟩ ⟨k,ck,rfl⟩
    exact (eq i k).mpr (ac i k ai ck)
  · rintro _ ⟨i,ai,rfl⟩
    exact (eq i 4).mpr (az i ai)
  · rintro _ _ ⟨i,bi,rfl⟩ ⟨k,ck,rfl⟩ no
    obtain ⟨hi,hk⟩ := bc i k bi ck (mt (eq i k).mpr no)
    exact ⟨congrArg f hi,congrArg f hk⟩
  · rintro _ ⟨i,bi,rfl⟩ e
    exact congrArg f (zb i bi ((eq i 4).mp e))
  · rintro _ ⟨i,ci,rfl⟩ e
    exact congrArg f (zc i ci ((eq i 4).mp e))

end Erdos151.Order67.Failure
