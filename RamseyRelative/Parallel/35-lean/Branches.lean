import Last

/-!
An exact negative certificate for the independent-transversal problem.
Each node names one outstanding demand. Its children must cover every
eligible member. F need not be an antichain. J need not be symmetric.
-/
namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct

variable {α : Type}

def remaining (J : α → α → Prop) (R : α → Prop) (q i : α) : Prop :=
  R i ∧ i ≠ q ∧ ¬ J q i ∧ ¬ J i q

def pending (F : (α → Prop) → Prop) (q : α) (D : α → Prop) : Prop :=
  F D ∧ ¬ D q

/-- An empty demand, or a demand with no available member, is a leaf. -/
inductive Refutes (J : α → α → Prop) : (α → Prop) → ((α → Prop) → Prop) → Prop
  | split {R : α → Prop} {F : (α → Prop) → Prop} {D : α → Prop} (req : F D)
      (all : ∀ q, D q → R q → ¬ J q q →
        Refutes J (remaining J R q) (pending F q)) : Refutes J R F

variable {J : α → α → Prop} {R D : α → Prop} {F : (α → Prop) → Prop}

theorem split_iff (req : F D) :
    (∃ V, TransversalFor J R F V) ↔
      ∃ q, D q ∧ R q ∧ ¬ J q q ∧
        ∃ L, TransversalFor J (remaining J R q) (pending F q) L := by
  constructor
  · rintro ⟨V, tr⟩
    obtain ⟨q, dq, vq⟩ := tr.meet D req
    refine ⟨q, dq, tr.sub q vq, tr.ind q q vq vq, fun i => V i ∧ i ≠ q, ?_,
      fun i j a b => tr.ind i j a.1 b.1, ?_⟩
    · exact fun i h => ⟨tr.sub i h.1, h.2, tr.ind q i vq h.1, tr.ind i q h.1 vq⟩
    · rintro A ⟨fa, nq⟩
      obtain ⟨i, ai, vi⟩ := tr.meet A fa
      refine ⟨i, ai, vi, ?_⟩
      rintro rfl
      exact nq ai
  · rintro ⟨q, _, rq, irr, L, tr⟩
    refine ⟨DegreeThree.Insert q L, ?_, ?_, ?_⟩
    · rintro i (rfl | li)
      · exact rq
      · exact (tr.sub i li).1
    · rintro i j (rfl | li) (rfl | lj)
      · exact irr
      · exact (tr.sub j lj).2.2.1
      · exact (tr.sub i li).2.2.2
      · exact tr.ind i j li lj
    · intro A fa
      by_cases aq : A q
      · exact ⟨q, aq, .inl rfl⟩
      · obtain ⟨i, ai, li⟩ := tr.meet A ⟨fa, aq⟩
        exact ⟨i, ai, .inr li⟩

theorem Refutes.sound (h : Refutes J R F) : ¬ ∃ V, TransversalFor J R F V := by
  induction h with
  | split req _ ih =>
    intro ok
    obtain ⟨q, dq, rq, irr, child⟩ := (split_iff req).mp ok
    exact ih q dq rq irr child

private theorem remaining_lt (d : Enumeration α) (J : α → α → Prop) {q : α} (rq : R q) :
    d.card (remaining J R q) < d.card R := by
  have sub : Inside (DegreeThree.Insert q (remaining J R q)) R := by
    rintro i (rfl | h)
    · exact rq
    · exact h.1
  have le := d.mono _ _ sub
  rw [d.counts q _ (fun h => h.2.1 rfl)] at le
  exact le

/-- Completeness uses only the finite enumeration and strict domain
decrease. The construction is a proposition-level proof. -/
theorem Refutes.complete (d : Enumeration α) (no : ¬ ∃ V, TransversalFor J R F V) :
    Refutes J R F := by
  suffices ∀ n, ∀ R F, d.card R < n → (¬ ∃ V, TransversalFor J R F V) → Refutes J R F from
    this _ R F (Nat.lt_succ_self _) no
  intro n
  induction n with
  | zero => intro _ _ lt; omega
  | succ n ih =>
    intro R F lt bad
    have demand : ∃ D, F D := by
      apply Classical.byContradiction
      intro none
      exact bad ⟨fun _ => False, fun _ h => h.elim, fun _ _ h => h.elim,
        fun D fd => False.elim (none ⟨D, fd⟩)⟩
    obtain ⟨D, req⟩ := demand
    apply Refutes.split req
    intro q dq rq irr
    apply ih _ _ (Nat.lt_of_lt_of_le (remaining_lt d J rq) (Nat.le_of_lt_succ lt))
    exact fun child => bad ((split_iff req).mpr ⟨q, dq, rq, irr, child⟩)

theorem refutes_iff (d : Enumeration α) :
    Refutes J R F ↔ ¬ ∃ V, TransversalFor J R F V :=
  ⟨Refutes.sound, Refutes.complete d⟩

/-- A two-level certificate need only exhibit two conflicting singletons. -/
theorem conflicting_singletons {a b : α} (edge : J a b)
    (fa : F (fun i => i = a)) (fb : F (fun i => i = b)) : Refutes J R F := by
  apply Refutes.split fa
  intro q eq _ irr
  subst q
  have ne : a ≠ b := by
    rintro rfl
    exact irr edge
  apply Refutes.split (D := fun i => i = b) ⟨fb, ne⟩
  intro i eq h
  subst i
  exact False.elim (h.2.2.1 edge)

variable {d : Enumeration α} {C : Nat} {P X X' Y U W T : α → Prop}

theorem no_last_row_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (p : Preliminary d J P C X X' Y U W T) :
    (¬ ∃ V, Works false d J P C (freeRows X X' Y U V W T)) ↔
      Refutes J (outside P X' (BothRows U W))
        (Demands d J P C X Y T (outside P X' (BothRows U W))) := by
  rw [exists_last_row_iff ext anc p, refutes_iff d]

/-- Failure on this one order requires covering every passing preliminary
choice, and the same ordered anchors are used throughout. -/
theorem no_five_rows_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X') :
    (¬ ∃ Y U V W T, Works false d J P C (freeRows X X' Y U V W T)) ↔
      ∀ Y U W T, Preliminary d J P C X X' Y U W T →
        Refutes J (outside P X' (BothRows U W))
          (Demands d J P C X Y T (outside P X' (BothRows U W))) := by
  constructor
  · intro no Y U W T p
    apply (no_last_row_iff ext anc p).mp
    rintro ⟨V, ok⟩
    exact no ⟨Y, U, V, W, T, ok⟩
  · rintro all ⟨Y, U, V, W, T, ok⟩
    have p := ((five_rows_iff ext anc _ _ _ _ _).mp ok).1
    exact (no_last_row_iff ext anc p).mpr (all _ _ _ _ p) ⟨V, ok⟩

end Erdos151.RamseyRelative.Repair
